// 顺序流水线核通用微架构冲刷与回滚探针（VexRiscv 只读 bind 观察模块，零侵入 RTL）
/* verilator coverage_off */
module VexRiscvUarchProbe(
  input wire       clk,
  input wire       reset,
  // 1. 各流水级冲刷与有效位
  input wire       if_ext_flush,
  input wire       ibus_rsp_flush,
  input wire       dec_valid,
  input wire       dec_flush_next,
  input wire       ex_valid,
  input wire       ex_flushed,
  input wire       ex_flush_next,
  input wire       mem_valid,
  input wire       mem_flushed,
  input wire       mem_flush_next,
  input wire       wb_valid,
  input wire       wb_flush_next,
  // 2. 分支/异常冲刷源
  input wire       br_jump_valid,
  input wire       br_pred_wrong,
  input wire       lsu_exc_valid,
  input wire       csr_jump_valid,
  input wire       csr_exc,
  input wire       ctx_switching,
  // 3. 旁路转发、相关与乘除多拍忙状态
  input wire       ex_bypassable,
  input wire       mem_bypassable,
  input wire       src0_hazard,
  input wire       src1_hazard,
  input wire       wb_buf_valid,
  input wire       ex_is_mul,
  input wire       mem_is_div,
  input wire       mem_div_done,
  // 4. 在途取指缓冲与数据总线请求
  input wire [2:0] ibus_pending,
  input wire [2:0] ibus_discard,
  input wire       ibus_rsp_valid,
  input wire       ibus_rsp_buf_occ,
  input wire       if_pred_jump_valid,
  input wire       dbus_cmd_valid,
  input wire       dbus_cmd_ready,
  input wire       dbus_cmd_wr,
  input wire       ex_dbus_skip,
  // 5. 通用 ALU/旁路转发/停顿/异常上下文
  input wire [1:0] ex_shift_ctrl,
  input wire       dec_is_stuck,
  input wire       dec_rs1_use,
  input wire       dec_rs2_use,
  input wire [4:0] dec_rs1,
  input wire [4:0] dec_rs2,
  input wire       ex_regfile_wr,
  input wire [4:0] ex_rd,
  input wire       mem_regfile_wr,
  input wire [4:0] mem_rd,
  input wire       dec_exc_valid,
  input wire [1:0] wb_env_ctrl,
  input wire [31:0] csr_bad_addr
);
  wire any_downstream_flush = ex_flush_next | mem_flush_next | wb_flush_next;
  wire ex_raw_match = (dec_rs1_use & (ex_rd == dec_rs1) & (dec_rs1 != 5'd0))
                    | (dec_rs2_use & (ex_rd == dec_rs2) & (dec_rs2 != 5'd0));
  wire mem_raw_match = (dec_rs1_use & (mem_rd == dec_rs1) & (dec_rs1 != 5'd0))
                     | (dec_rs2_use & (mem_rd == dec_rs2) & (dec_rs2 != 5'd0));
/* verilator coverage_on */
  // 共性冲刷探针
  reg p_if_flush_valid;
  reg p_ex_flush_valid;
  reg p_mem_flush_valid;
  reg p_branch_mispred;
  reg p_lsu_trap;
  reg p_csr_trap_or_xret;
  // 数据通路/旁路/记分牌撤回探针
  reg p_flush_with_ex_bypass;
  reg p_flush_with_mem_bypass;
  reg p_flush_with_src_hazard;
  reg p_flush_with_wb_buffer;
  reg p_flush_with_mul_active;
  reg p_flush_with_div_busy;
  // 预取缓冲与在途总线回滚探针
  reg p_flush_ibus_pending;
  reg p_ibus_discard_active;
  reg p_flush_dbus_cmd_pending;
  reg p_flush_dbus_skip;
  // 通用顺序流水线 ALU/分支/旁路/停顿/预取一致/陷入探针
  reg p_alu_shift_exec;
  reg p_branch_taken_pred_hit;
  reg p_decode_pred_jump;
  reg p_bypass_ex_raw;
  reg p_bypass_mem_raw;
  reg p_hazard_stall;
  reg p_ibus_rsp_buf_flush;
  reg p_store_with_ibus_prefetch;
  reg p_decode_exception;
  reg p_trap_env_or_mtval;
/* verilator coverage_off */

  always @(posedge clk) begin
    if (reset) begin
      p_if_flush_valid           <= 1'b0;
      p_ex_flush_valid           <= 1'b0;
      p_mem_flush_valid          <= 1'b0;
      p_branch_mispred           <= 1'b0;
      p_lsu_trap                 <= 1'b0;
      p_csr_trap_or_xret         <= 1'b0;
      p_flush_with_ex_bypass     <= 1'b0;
      p_flush_with_mem_bypass    <= 1'b0;
      p_flush_with_src_hazard    <= 1'b0;
      p_flush_with_wb_buffer     <= 1'b0;
      p_flush_with_mul_active    <= 1'b0;
      p_flush_with_div_busy      <= 1'b0;
      p_flush_ibus_pending       <= 1'b0;
      p_ibus_discard_active      <= 1'b0;
      p_flush_dbus_cmd_pending   <= 1'b0;
      p_flush_dbus_skip          <= 1'b0;
      p_alu_shift_exec           <= 1'b0;
      p_branch_taken_pred_hit    <= 1'b0;
      p_decode_pred_jump         <= 1'b0;
      p_bypass_ex_raw            <= 1'b0;
      p_bypass_mem_raw           <= 1'b0;
      p_hazard_stall             <= 1'b0;
      p_ibus_rsp_buf_flush       <= 1'b0;
      p_store_with_ibus_prefetch <= 1'b0;
      p_decode_exception         <= 1'b0;
      p_trap_env_or_mtval        <= 1'b0;
    end else begin
      p_if_flush_valid           <= if_ext_flush & dec_valid;
      p_ex_flush_valid           <= ex_flushed & ex_valid;
      p_mem_flush_valid          <= mem_flushed & mem_valid;
      p_branch_mispred           <= br_jump_valid & br_pred_wrong;
      p_lsu_trap                 <= lsu_exc_valid & mem_valid;
      p_csr_trap_or_xret         <= csr_jump_valid & (csr_exc | ctx_switching);
      p_flush_with_ex_bypass     <= any_downstream_flush & ex_valid & ex_bypassable;
      p_flush_with_mem_bypass    <= (mem_flush_next | wb_flush_next) & mem_valid & mem_bypassable;
      p_flush_with_src_hazard    <= any_downstream_flush & dec_valid & (src0_hazard | src1_hazard);
      p_flush_with_wb_buffer     <= any_downstream_flush & wb_buf_valid;
      p_flush_with_mul_active    <= (ex_flushed | mem_flush_next) & ex_valid & ex_is_mul;
      p_flush_with_div_busy      <= (mem_flushed | wb_flush_next) & mem_valid & mem_is_div & ~mem_div_done;
      p_flush_ibus_pending       <= ibus_rsp_flush & (ibus_pending != 3'd0);
      p_ibus_discard_active      <= (ibus_discard != 3'd0) & ibus_rsp_valid;
      p_flush_dbus_cmd_pending   <= ex_flushed & dbus_cmd_valid & ~dbus_cmd_ready;
      p_flush_dbus_skip          <= ex_flushed & ex_dbus_skip;
      p_alu_shift_exec           <= ex_valid & (ex_shift_ctrl != 2'd0);
      p_branch_taken_pred_hit    <= br_jump_valid & ~br_pred_wrong;
      p_decode_pred_jump         <= if_pred_jump_valid & dec_valid;
      p_bypass_ex_raw            <= dec_valid & ex_valid & ex_regfile_wr & ex_bypassable & ex_raw_match;
      p_bypass_mem_raw           <= dec_valid & mem_valid & mem_regfile_wr & mem_bypassable & mem_raw_match;
      p_hazard_stall             <= dec_valid & (src0_hazard | src1_hazard) & dec_is_stuck;
      p_ibus_rsp_buf_flush       <= ibus_rsp_flush & ibus_rsp_buf_occ;
      p_store_with_ibus_prefetch <= dbus_cmd_valid & dbus_cmd_wr & ((ibus_pending != 3'd0) | ibus_rsp_buf_occ);
      p_decode_exception         <= dec_exc_valid & dec_valid;
      p_trap_env_or_mtval        <= csr_exc & ((wb_env_ctrl != 2'd0) | (csr_bad_addr != 32'd0));
    end
  end
endmodule

bind VexRiscv VexRiscvUarchProbe u_isla_uarch_probe(
  .clk                (clk),
  .reset              (reset),
  .if_ext_flush       (IBusSimplePlugin_externalFlush),
  .ibus_rsp_flush     (IBusSimplePlugin_iBusRsp_flush),
  .dec_valid          (decode_arbitration_isValid),
  .dec_flush_next     (decode_arbitration_flushNext),
  .ex_valid           (execute_arbitration_isValid),
  .ex_flushed         (execute_arbitration_isFlushed),
  .ex_flush_next      (execute_arbitration_flushNext),
  .mem_valid          (memory_arbitration_isValid),
  .mem_flushed        (memory_arbitration_isFlushed),
  .mem_flush_next     (memory_arbitration_flushNext),
  .wb_valid           (writeBack_arbitration_isValid),
  .wb_flush_next      (writeBack_arbitration_flushNext),
  .br_jump_valid      (BranchPlugin_jumpInterface_valid),
  .br_pred_wrong      (IBusSimplePlugin_decodePrediction_rsp_wasWrong),
  .lsu_exc_valid      (DBusSimplePlugin_memoryExceptionPort_valid),
  .csr_jump_valid     (CsrPlugin_jumpInterface_valid),
  .csr_exc            (CsrPlugin_exception),
  .ctx_switching      (contextSwitching),
  .ex_bypassable      (execute_BYPASSABLE_EXECUTE_STAGE),
  .mem_bypassable     (memory_BYPASSABLE_MEMORY_STAGE),
  .src0_hazard        (HazardSimplePlugin_src0Hazard),
  .src1_hazard        (HazardSimplePlugin_src1Hazard),
  .wb_buf_valid       (HazardSimplePlugin_writeBackBuffer_valid),
  .ex_is_mul          (execute_IS_MUL),
  .mem_is_div         (memory_IS_DIV),
  .mem_div_done       (memory_DivPlugin_div_done),
  .ibus_pending       (IBusSimplePlugin_pending_value),
  .ibus_discard       (IBusSimplePlugin_rspJoin_rspBuffer_discardCounter),
  .ibus_rsp_valid     (iBus_rsp_valid),
  .ibus_rsp_buf_occ   (IBusSimplePlugin_rspJoin_rspBuffer_c_io_occupancy[0]),
  .if_pred_jump_valid (IBusSimplePlugin_predictionJumpInterface_valid),
  .dbus_cmd_valid     (dBus_cmd_valid),
  .dbus_cmd_ready     (dBus_cmd_ready),
  .dbus_cmd_wr        (dBus_cmd_payload_wr),
  .ex_dbus_skip       (execute_DBusSimplePlugin_skipCmd),
  .ex_shift_ctrl      (execute_SHIFT_CTRL),
  .dec_is_stuck       (decode_arbitration_isStuck),
  .dec_rs1_use        (decode_RS1_USE),
  .dec_rs2_use        (decode_RS2_USE),
  .dec_rs1            (decode_INSTRUCTION[19:15]),
  .dec_rs2            (decode_INSTRUCTION[24:20]),
  .ex_regfile_wr      (execute_REGFILE_WRITE_VALID),
  .ex_rd              (execute_INSTRUCTION[11:7]),
  .mem_regfile_wr     (memory_REGFILE_WRITE_VALID),
  .mem_rd             (memory_INSTRUCTION[11:7]),
  .dec_exc_valid      (decodeExceptionPort_valid),
  .wb_env_ctrl        (writeBack_ENV_CTRL),
  .csr_bad_addr       (CsrPlugin_exceptionPortCtrl_exceptionContext_badAddr)
);
