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
  input wire       dbus_cmd_valid,
  input wire       dbus_cmd_ready,
  input wire       ex_dbus_skip
);
  wire any_downstream_flush = ex_flush_next | mem_flush_next | wb_flush_next;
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
/* verilator coverage_off */

  always @(posedge clk) begin
    if (reset) begin
      p_if_flush_valid         <= 1'b0;
      p_ex_flush_valid         <= 1'b0;
      p_mem_flush_valid        <= 1'b0;
      p_branch_mispred         <= 1'b0;
      p_lsu_trap               <= 1'b0;
      p_csr_trap_or_xret       <= 1'b0;
      p_flush_with_ex_bypass   <= 1'b0;
      p_flush_with_mem_bypass  <= 1'b0;
      p_flush_with_src_hazard  <= 1'b0;
      p_flush_with_wb_buffer   <= 1'b0;
      p_flush_with_mul_active  <= 1'b0;
      p_flush_with_div_busy    <= 1'b0;
      p_flush_ibus_pending     <= 1'b0;
      p_ibus_discard_active    <= 1'b0;
      p_flush_dbus_cmd_pending <= 1'b0;
      p_flush_dbus_skip        <= 1'b0;
    end else begin
      p_if_flush_valid         <= if_ext_flush & dec_valid;
      p_ex_flush_valid         <= ex_flushed & ex_valid;
      p_mem_flush_valid        <= mem_flushed & mem_valid;
      p_branch_mispred         <= br_jump_valid & br_pred_wrong;
      p_lsu_trap               <= lsu_exc_valid & mem_valid;
      p_csr_trap_or_xret       <= csr_jump_valid & (csr_exc | ctx_switching);
      p_flush_with_ex_bypass   <= any_downstream_flush & ex_valid & ex_bypassable;
      p_flush_with_mem_bypass  <= (mem_flush_next | wb_flush_next) & mem_valid & mem_bypassable;
      p_flush_with_src_hazard  <= any_downstream_flush & dec_valid & (src0_hazard | src1_hazard);
      p_flush_with_wb_buffer   <= any_downstream_flush & wb_buf_valid;
      p_flush_with_mul_active  <= (ex_flushed | mem_flush_next) & ex_valid & ex_is_mul;
      p_flush_with_div_busy    <= (mem_flushed | wb_flush_next) & mem_valid & mem_is_div & ~mem_div_done;
      p_flush_ibus_pending     <= ibus_rsp_flush & (ibus_pending != 3'd0);
      p_ibus_discard_active    <= (ibus_discard != 3'd0) & ibus_rsp_valid;
      p_flush_dbus_cmd_pending <= ex_flushed & dbus_cmd_valid & ~dbus_cmd_ready;
      p_flush_dbus_skip        <= ex_flushed & ex_dbus_skip;
    end
  end
endmodule

bind VexRiscv VexRiscvUarchProbe u_isla_uarch_probe(
  .clk             (clk),
  .reset           (reset),
  .if_ext_flush    (IBusSimplePlugin_externalFlush),
  .ibus_rsp_flush  (IBusSimplePlugin_iBusRsp_flush),
  .dec_valid       (decode_arbitration_isValid),
  .dec_flush_next  (decode_arbitration_flushNext),
  .ex_valid        (execute_arbitration_isValid),
  .ex_flushed      (execute_arbitration_isFlushed),
  .ex_flush_next   (execute_arbitration_flushNext),
  .mem_valid       (memory_arbitration_isValid),
  .mem_flushed     (memory_arbitration_isFlushed),
  .mem_flush_next  (memory_arbitration_flushNext),
  .wb_valid        (writeBack_arbitration_isValid),
  .wb_flush_next   (writeBack_arbitration_flushNext),
  .br_jump_valid   (BranchPlugin_jumpInterface_valid),
  .br_pred_wrong   (IBusSimplePlugin_decodePrediction_rsp_wasWrong),
  .lsu_exc_valid   (DBusSimplePlugin_memoryExceptionPort_valid),
  .csr_jump_valid  (CsrPlugin_jumpInterface_valid),
  .csr_exc         (CsrPlugin_exception),
  .ctx_switching   (contextSwitching),
  .ex_bypassable   (execute_BYPASSABLE_EXECUTE_STAGE),
  .mem_bypassable  (memory_BYPASSABLE_MEMORY_STAGE),
  .src0_hazard     (HazardSimplePlugin_src0Hazard),
  .src1_hazard     (HazardSimplePlugin_src1Hazard),
  .wb_buf_valid    (HazardSimplePlugin_writeBackBuffer_valid),
  .ex_is_mul       (execute_IS_MUL),
  .mem_is_div      (memory_IS_DIV),
  .mem_div_done    (memory_DivPlugin_div_done),
  .ibus_pending    (IBusSimplePlugin_pending_value),
  .ibus_discard    (IBusSimplePlugin_rspJoin_rspBuffer_discardCounter),
  .ibus_rsp_valid  (iBus_rsp_valid),
  .dbus_cmd_valid  (dBus_cmd_valid),
  .dbus_cmd_ready  (dBus_cmd_ready),
  .ex_dbus_skip    (execute_DBusSimplePlugin_skipCmd)
);
