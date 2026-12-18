// 顺序流水线核通用微架构冲刷、停顿与回滚探针（Ibex 只读 bind 观察模块，零侵入 RTL）
/* verilator coverage_off */
module IbexUarchProbe(
  input wire       clk_i,
  input wire       rst_ni,
  // 1. 流水级有效、冲刷与控制重定向
  input wire       instr_valid_id,
  input wire       flush_id,
  input wire       pc_set,
  input wire [2:0] pc_mux_id,
  input wire       branch_set,
  input wire       jump_set,
  input wire       stall_branch,
  input wire       stall_jump,
  // 2. 异常与 CSR 冒险/冲刷
  input wire       csr_pipe_flush,
  input wire       illegal_csr_insn_id,
  input wire       illegal_insn_id,
  // 3. EX 乘除多周期停顿
  input wire       ex_valid,
  input wire       mult_en_ex,
  input wire       div_en_ex,
  input wire       stall_multdiv,
  // 4. LSU 访存停顿、非对齐拆分、异常取消与在途
  input wire       stall_mem,
  input wire       lsu_req,
  input wire       lsu_addr_incr_req,
  input wire       lsu_split_misaligned,
  input wire       lsu_load_err,
  input wire       lsu_store_err,
  input wire       lsu_resp_err,
  input wire       lsu_resp_valid,
  input wire       expecting_load_resp,
  input wire       expecting_store_resp,
  input wire       lsu_busy,
  input wire       data_req_out,
  input wire       data_gnt_i,
  // 5. 前递/相关与取指总线在途
  input wire       rf_rd_a_wb_match,
  input wire       rf_rd_b_wb_match,
  input wire       stall_ld_hz,
  input wire       if_busy,
  input wire       instr_req_o,
  input wire       instr_gnt_i
);
  wire pc_mux_is_jump = (pc_mux_id == 3'd1); // PC_JUMP
  wire pc_mux_is_exc  = (pc_mux_id == 3'd2); // PC_EXC
  wire pc_mux_is_eret = (pc_mux_id == 3'd3); // PC_ERET
/* verilator coverage_on */
  // 流水线冲刷与分支跳转重定向探针
  reg p_if_flush_valid;
  reg p_id_flush_valid;
  reg p_branch_taken_redirect;
  reg p_jump_redirect;
  reg p_branch_stall_multi;
  reg p_jump_stall_multi;
  // 异常与 CSR 冒险/冲刷探针
  reg p_trap_redirect;
  reg p_eret_redirect;
  reg p_csr_pipe_flush;
  reg p_csr_illegal_trap;
  reg p_illegal_insn_trap;
  // ALU/乘除多周期停顿与冲刷交互探针
  reg p_mul_multicycle_stall;
  reg p_div_multicycle_stall;
  reg p_flush_with_multdiv_busy;
  // LSU 访存停顿、非对齐拆分与异常取消探针
  reg p_lsu_stall_mem;
  reg p_lsu_misaligned_split;
  reg p_lsu_fault_cancel;
  reg p_flush_with_lsu_pending;
  // 旁路相关与在途取指回滚探针
  reg p_rf_wb_hazard_fwd;
  reg p_flush_ibus_pending;
/* verilator coverage_off */

  always @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      p_if_flush_valid          <= 1'b0;
      p_id_flush_valid          <= 1'b0;
      p_branch_taken_redirect   <= 1'b0;
      p_jump_redirect           <= 1'b0;
      p_branch_stall_multi      <= 1'b0;
      p_jump_stall_multi        <= 1'b0;
      p_trap_redirect           <= 1'b0;
      p_eret_redirect           <= 1'b0;
      p_csr_pipe_flush          <= 1'b0;
      p_csr_illegal_trap        <= 1'b0;
      p_illegal_insn_trap       <= 1'b0;
      p_mul_multicycle_stall    <= 1'b0;
      p_div_multicycle_stall    <= 1'b0;
      p_flush_with_multdiv_busy <= 1'b0;
      p_lsu_stall_mem           <= 1'b0;
      p_lsu_misaligned_split    <= 1'b0;
      p_lsu_fault_cancel        <= 1'b0;
      p_flush_with_lsu_pending  <= 1'b0;
      p_rf_wb_hazard_fwd        <= 1'b0;
      p_flush_ibus_pending      <= 1'b0;
    end else begin
      p_if_flush_valid          <= pc_set & instr_valid_id;
      p_id_flush_valid          <= flush_id & instr_valid_id;
      p_branch_taken_redirect   <= pc_set & pc_mux_is_jump & branch_set;
      p_jump_redirect           <= pc_set & pc_mux_is_jump & jump_set;
      p_branch_stall_multi      <= instr_valid_id & stall_branch;
      p_jump_stall_multi        <= instr_valid_id & stall_jump;
      p_trap_redirect           <= pc_set & pc_mux_is_exc;
      p_eret_redirect           <= pc_set & pc_mux_is_eret;
      p_csr_pipe_flush          <= csr_pipe_flush & instr_valid_id;
      p_csr_illegal_trap        <= illegal_csr_insn_id & instr_valid_id;
      p_illegal_insn_trap       <= illegal_insn_id & instr_valid_id;
      p_mul_multicycle_stall    <= instr_valid_id & mult_en_ex & stall_multdiv;
      p_div_multicycle_stall    <= instr_valid_id & div_en_ex & stall_multdiv;
      p_flush_with_multdiv_busy <= (flush_id | pc_set) & (mult_en_ex | div_en_ex) & ~ex_valid;
      p_lsu_stall_mem           <= instr_valid_id & stall_mem;
      p_lsu_misaligned_split    <= lsu_req & (lsu_addr_incr_req | lsu_split_misaligned);
      p_lsu_fault_cancel        <= (lsu_load_err | lsu_store_err | lsu_resp_err) &
                                   (expecting_load_resp | expecting_store_resp | lsu_resp_valid);
      p_flush_with_lsu_pending  <= (flush_id | pc_set) & (lsu_busy | (data_req_out & ~data_gnt_i));
      p_rf_wb_hazard_fwd        <= instr_valid_id & (rf_rd_a_wb_match | rf_rd_b_wb_match | stall_ld_hz);
      p_flush_ibus_pending      <= pc_set & (if_busy | (instr_req_o & ~instr_gnt_i));
    end
  end
endmodule

bind ibex_core IbexUarchProbe u_isla_uarch_probe(
  .clk_i                (clk_i),
  .rst_ni               (rst_ni),
  .instr_valid_id       (instr_valid_id),
  .flush_id             (id_stage_i.flush_id),
  .pc_set               (pc_set),
  .pc_mux_id            (pc_mux_id),
  .branch_set           (id_stage_i.branch_set),
  .jump_set             (id_stage_i.jump_set),
  .stall_branch         (id_stage_i.stall_branch),
  .stall_jump           (id_stage_i.stall_jump),
  .csr_pipe_flush       (id_stage_i.csr_pipe_flush),
  .illegal_csr_insn_id  (illegal_csr_insn_id),
  .illegal_insn_id      (illegal_insn_id),
  .ex_valid             (ex_valid),
  .mult_en_ex           (mult_en_ex),
  .div_en_ex            (div_en_ex),
  .stall_multdiv        (id_stage_i.stall_multdiv),
  .stall_mem            (id_stage_i.stall_mem),
  .lsu_req              (lsu_req),
  .lsu_addr_incr_req    (lsu_addr_incr_req),
  .lsu_split_misaligned (load_store_unit_i.split_misaligned_access),
  .lsu_load_err         (lsu_load_err),
  .lsu_store_err        (lsu_store_err),
  .lsu_resp_err         (lsu_resp_err),
  .lsu_resp_valid       (lsu_resp_valid),
  .expecting_load_resp  (expecting_load_resp_id),
  .expecting_store_resp (expecting_store_resp_id),
  .lsu_busy             (lsu_busy),
  .data_req_out         (data_req_out),
  .data_gnt_i           (data_gnt_i),
  .rf_rd_a_wb_match     (rf_rd_a_wb_match),
  .rf_rd_b_wb_match     (rf_rd_b_wb_match),
  .stall_ld_hz          (id_stage_i.stall_ld_hz),
  .if_busy              (if_busy),
  .instr_req_o          (instr_req_o),
  .instr_gnt_i          (instr_gnt_i)
);
