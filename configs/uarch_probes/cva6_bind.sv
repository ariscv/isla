// 顺序发射/记分板乱序写回核通用微架构冲刷、记分板回滚、前递停顿与提交边界探针（CVA6 只读 bind 模块，零侵入 RTL）
/* verilator coverage_off */
module Cva6CtrlFlushProbe(
  input wire clk_i,
  input wire rst_ni,
  input wire br_valid,
  input wire br_mispredict,
  input wire ex_valid,
  input wire eret,
  input wire flush_csr,
  input wire sfence_vma,
  input wire fence_i,
  input wire flush_commit,
  input wire flush_unissued,
  input wire flush_ex,
  input wire flush_tlb,
  input wire flush_icache
);
/* verilator coverage_on */
  reg p_ctrl_branch_mispred;
  reg p_ctrl_trap_flush;
  reg p_ctrl_eret_flush;
  reg p_ctrl_csr_flush;
  reg p_ctrl_sfence_flush;
  reg p_ctrl_fence_i_flush;
  reg p_ctrl_commit_flush;
  reg p_ctrl_unissued_only_flush;
/* verilator coverage_off */
  always @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      p_ctrl_branch_mispred      <= 1'b0;
      p_ctrl_trap_flush          <= 1'b0;
      p_ctrl_eret_flush          <= 1'b0;
      p_ctrl_csr_flush           <= 1'b0;
      p_ctrl_sfence_flush        <= 1'b0;
      p_ctrl_fence_i_flush       <= 1'b0;
      p_ctrl_commit_flush        <= 1'b0;
      p_ctrl_unissued_only_flush <= 1'b0;
    end else begin
      p_ctrl_branch_mispred      <= br_valid & br_mispredict;
      p_ctrl_trap_flush          <= ex_valid & flush_ex;
      p_ctrl_eret_flush          <= eret & flush_ex;
      p_ctrl_csr_flush           <= flush_csr & flush_ex;
      p_ctrl_sfence_flush        <= sfence_vma & flush_tlb;
      p_ctrl_fence_i_flush       <= fence_i & flush_icache;
      p_ctrl_commit_flush        <= flush_commit & flush_ex;
      p_ctrl_unissued_only_flush <= flush_unissued & ~flush_ex;
    end
  end
endmodule

module Cva6ScoreboardProbe(
  input wire clk_i,
  input wire rst_ni,
  input wire sb_full,
  input wire flush,
  input wire flush_unissued,
  input wire decoded_valid0,
  input wire any_inflight,
  input wire multi_inflight,
  input wire any_wb,
  input wire multi_wb,
  input wire bmiss,
  input wire commit_drop0
);
/* verilator coverage_on */
  reg p_sb_full;
  reg p_sb_flush_while_inflight;
  reg p_sb_flush_multi_inflight;
  reg p_sb_unissued_flush_with_decoded;
  reg p_sb_ooo_wb_multi;
  reg p_sb_wb_during_flush;
  reg p_sb_bmiss_with_inflight;
  reg p_sb_commit_drop;
/* verilator coverage_off */
  always @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      p_sb_full                        <= 1'b0;
      p_sb_flush_while_inflight        <= 1'b0;
      p_sb_flush_multi_inflight        <= 1'b0;
      p_sb_unissued_flush_with_decoded <= 1'b0;
      p_sb_ooo_wb_multi                <= 1'b0;
      p_sb_wb_during_flush             <= 1'b0;
      p_sb_bmiss_with_inflight         <= 1'b0;
      p_sb_commit_drop                 <= 1'b0;
    end else begin
      p_sb_full                        <= sb_full;
      p_sb_flush_while_inflight        <= flush & any_inflight;
      p_sb_flush_multi_inflight        <= flush & multi_inflight;
      p_sb_unissued_flush_with_decoded <= flush_unissued & decoded_valid0;
      p_sb_ooo_wb_multi                <= multi_wb;
      p_sb_wb_during_flush             <= flush & any_wb;
      p_sb_bmiss_with_inflight         <= bmiss & any_inflight;
      p_sb_commit_drop                 <= commit_drop0;
    end
  end
endmodule

module Cva6IssueFwdProbe(
  input wire clk_i,
  input wire rst_ni,
  input wire stall_in,
  input wire stall_issue,
  input wire stall_raw0,
  input wire fwd_rs1_0,
  input wire fwd_rs2_0,
  input wire issue_ack0,
  input wire flu_ready,
  input wire lsu_ready,
  input wire fpu_ready
);
/* verilator coverage_on */
  reg p_issue_raw_stall;
  reg p_issue_fwd_rs1;
  reg p_issue_fwd_rs2;
  reg p_issue_fwd_both;
  reg p_issue_fu_backpressure;
  reg p_issue_stall_with_fwd;
/* verilator coverage_off */
  always @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      p_issue_raw_stall       <= 1'b0;
      p_issue_fwd_rs1         <= 1'b0;
      p_issue_fwd_rs2         <= 1'b0;
      p_issue_fwd_both        <= 1'b0;
      p_issue_fu_backpressure <= 1'b0;
      p_issue_stall_with_fwd  <= 1'b0;
    end else begin
      p_issue_raw_stall       <= stall_raw0;
      p_issue_fwd_rs1         <= fwd_rs1_0 & issue_ack0;
      p_issue_fwd_rs2         <= fwd_rs2_0 & issue_ack0;
      p_issue_fwd_both        <= fwd_rs1_0 & fwd_rs2_0 & issue_ack0;
      p_issue_fu_backpressure <= stall_issue & (~flu_ready | ~lsu_ready | ~fpu_ready);
      p_issue_stall_with_fwd  <= stall_in & (fwd_rs1_0 | fwd_rs2_0);
    end
  end
endmodule

module Cva6ExStageProbe(
  input wire clk_i,
  input wire rst_ni,
  input wire flush,
  input wire alu_valid0,
  input wire mult_valid0,
  input wire lsu_valid0,
  input wire csr_valid0,
  input wire csr_commit,
  input wire flu_ready,
  input wire flu_valid,
  input wire lsu_ready,
  input wire load_valid,
  input wire store_valid,
  input wire load_exc_valid,
  input wire store_exc_valid,
  input wire no_st_pending,
  input wire resolve_branch
);
/* verilator coverage_on */
  reg p_ex_flush_with_lsu_inflight;
  reg p_ex_flush_with_mult_or_flu;
  reg p_ex_flush_with_csr;
  reg p_ex_branch_with_lsu_busy;
  reg p_ex_load_exc;
  reg p_ex_store_exc;
  reg p_ex_load_store_same_cyc;
  reg p_ex_flu_lsu_wb_same_cyc;
/* verilator coverage_off */
  always @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      p_ex_flush_with_lsu_inflight <= 1'b0;
      p_ex_flush_with_mult_or_flu  <= 1'b0;
      p_ex_flush_with_csr          <= 1'b0;
      p_ex_branch_with_lsu_busy    <= 1'b0;
      p_ex_load_exc                <= 1'b0;
      p_ex_store_exc               <= 1'b0;
      p_ex_load_store_same_cyc     <= 1'b0;
      p_ex_flu_lsu_wb_same_cyc     <= 1'b0;
    end else begin
      p_ex_flush_with_lsu_inflight <= flush & (lsu_valid0 | load_valid | store_valid | ~lsu_ready);
      p_ex_flush_with_mult_or_flu  <= flush & (mult_valid0 | alu_valid0 | ~flu_ready);
      p_ex_flush_with_csr          <= flush & (csr_valid0 | csr_commit);
      p_ex_branch_with_lsu_busy    <= resolve_branch & (~lsu_ready | ~no_st_pending);
      p_ex_load_exc                <= load_valid & load_exc_valid;
      p_ex_store_exc               <= store_valid & store_exc_valid;
      p_ex_load_store_same_cyc     <= load_valid & store_valid;
      p_ex_flu_lsu_wb_same_cyc     <= flu_valid & (load_valid | store_valid);
    end
  end
endmodule

module Cva6CommitProbe(
  input wire clk_i,
  input wire rst_ni,
  input wire exc_valid,
  input wire csr_exc_valid,
  input wire commit_lsu,
  input wire commit_lsu_ready,
  input wire amo_valid_commit,
  input wire commit_csr,
  input wire no_st_pending,
  input wire sfence_vma,
  input wire shared_tlb_flush_busy
);
/* verilator coverage_on */
  reg p_commit_exc;
  reg p_commit_csr_exc;
  reg p_commit_store_commit;
  reg p_commit_store_stall;
  reg p_commit_amo;
  reg p_commit_csr_with_st_pending;
  reg p_commit_exc_with_st_pending;
  reg p_commit_sfence_stalled;
/* verilator coverage_off */
  always @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      p_commit_exc                 <= 1'b0;
      p_commit_csr_exc             <= 1'b0;
      p_commit_store_commit        <= 1'b0;
      p_commit_store_stall         <= 1'b0;
      p_commit_amo                 <= 1'b0;
      p_commit_csr_with_st_pending <= 1'b0;
      p_commit_exc_with_st_pending <= 1'b0;
      p_commit_sfence_stalled      <= 1'b0;
    end else begin
      p_commit_exc                 <= exc_valid;
      p_commit_csr_exc             <= csr_exc_valid;
      p_commit_store_commit        <= commit_lsu & commit_lsu_ready;
      p_commit_store_stall         <= commit_lsu & ~commit_lsu_ready;
      p_commit_amo                 <= amo_valid_commit;
      p_commit_csr_with_st_pending <= commit_csr & ~no_st_pending;
      p_commit_exc_with_st_pending <= exc_valid & ~no_st_pending;
      p_commit_sfence_stalled      <= sfence_vma & (~no_st_pending | shared_tlb_flush_busy);
    end
  end
endmodule

module Cva6CsrProbe(
  input wire       clk_i,
  input wire       rst_ni,
  input wire       flush_csr,
  input wire       eret,
  input wire       csr_exc_valid,
  input wire [1:0] priv_lvl,
  input wire       en_translation,
  input wire       en_ld_st_translation
);
  reg [1:0] priv_lvl_d1;
  reg       en_translation_d1;
  reg       en_ld_st_translation_d1;
/* verilator coverage_on */
  reg p_csr_side_effect_flush;
  reg p_csr_eret;
  reg p_csr_exc;
  reg p_csr_priv_transition;
  reg p_csr_translation_toggle;
  reg p_csr_ldst_translation_toggle;
/* verilator coverage_off */
  always @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      priv_lvl_d1                   <= 2'b11;
      en_translation_d1             <= 1'b0;
      en_ld_st_translation_d1       <= 1'b0;
      p_csr_side_effect_flush       <= 1'b0;
      p_csr_eret                    <= 1'b0;
      p_csr_exc                     <= 1'b0;
      p_csr_priv_transition         <= 1'b0;
      p_csr_translation_toggle      <= 1'b0;
      p_csr_ldst_translation_toggle <= 1'b0;
    end else begin
      priv_lvl_d1                   <= priv_lvl;
      en_translation_d1             <= en_translation;
      en_ld_st_translation_d1       <= en_ld_st_translation;
      p_csr_side_effect_flush       <= flush_csr;
      p_csr_eret                    <= eret;
      p_csr_exc                     <= csr_exc_valid;
      p_csr_priv_transition         <= (priv_lvl != priv_lvl_d1);
      p_csr_translation_toggle      <= (en_translation != en_translation_d1);
      p_csr_ldst_translation_toggle <= (en_ld_st_translation != en_ld_st_translation_d1);
    end
  end
endmodule

bind controller Cva6CtrlFlushProbe u_isla_ctrl_probe(
  .clk_i          (clk_i),
  .rst_ni         (rst_ni),
  .br_valid       (resolved_branch_i.valid),
  .br_mispredict  (resolved_branch_i.is_mispredict),
  .ex_valid       (ex_valid_i),
  .eret           (eret_i),
  .flush_csr      (flush_csr_i),
  .sfence_vma     (sfence_vma_i),
  .fence_i        (fence_i_i),
  .flush_commit   (flush_commit_i),
  .flush_unissued (flush_unissued_instr_o),
  .flush_ex       (flush_ex_o),
  .flush_tlb      (flush_tlb_o),
  .flush_icache   (flush_icache_o)
);

bind scoreboard Cva6ScoreboardProbe u_isla_sb_probe(
  .clk_i          (clk_i),
  .rst_ni         (rst_ni),
  .sb_full        (sb_full_o),
  .flush          (flush_i),
  .flush_unissued (flush_unissued_instr_i),
  .decoded_valid0 (decoded_instr_valid_i[0]),
  .any_inflight   (|still_issued),
  .multi_inflight ((still_issued & (still_issued - 1)) != '0),
  .any_wb         (|wt_valid_i),
  .multi_wb       ((wt_valid_i & (wt_valid_i - 1)) != '0),
  .bmiss          (bmiss),
  .commit_drop0   (commit_drop_o[0])
);

bind issue_read_operands Cva6IssueFwdProbe u_isla_issue_probe(
  .clk_i       (clk_i),
  .rst_ni      (rst_ni),
  .stall_in    (stall_i),
  .stall_issue (stall_issue_o),
  .stall_raw0  (stall_raw[0]),
  .fwd_rs1_0   (forward_rs1[0]),
  .fwd_rs2_0   (forward_rs2[0]),
  .issue_ack0  (issue_ack_o[0]),
  .flu_ready   (flu_ready_i),
  .lsu_ready   (lsu_ready_i),
  .fpu_ready   (fpu_ready_i)
);

bind ex_stage Cva6ExStageProbe u_isla_ex_probe(
  .clk_i           (clk_i),
  .rst_ni          (rst_ni),
  .flush           (flush_i),
  .alu_valid0      (alu_valid_i[0]),
  .mult_valid0     (mult_valid_i[0]),
  .lsu_valid0      (lsu_valid_i[0]),
  .csr_valid0      (csr_valid_i[0]),
  .csr_commit      (csr_commit_i),
  .flu_ready       (flu_ready_o),
  .flu_valid       (flu_valid_o),
  .lsu_ready       (lsu_ready_o),
  .load_valid      (load_valid_o),
  .store_valid     (store_valid_o),
  .load_exc_valid  (load_exception_o.valid),
  .store_exc_valid (store_exception_o.valid),
  .no_st_pending   (no_st_pending_o),
  .resolve_branch  (resolve_branch_o)
);

bind commit_stage Cva6CommitProbe u_isla_commit_probe(
  .clk_i                 (clk_i),
  .rst_ni                (rst_ni),
  .exc_valid             (exception_o.valid),
  .csr_exc_valid         (csr_exception_i.valid),
  .commit_lsu            (commit_lsu_o),
  .commit_lsu_ready      (commit_lsu_ready_i),
  .amo_valid_commit      (amo_valid_commit_o),
  .commit_csr            (commit_csr_o),
  .no_st_pending         (no_st_pending_i),
  .sfence_vma            (sfence_vma_o),
  .shared_tlb_flush_busy (shared_tlb_flush_busy_i)
);

bind csr_regfile Cva6CsrProbe u_isla_csr_probe(
  .clk_i                (clk_i),
  .rst_ni               (rst_ni),
  .flush_csr            (flush_o),
  .eret                 (eret_o),
  .csr_exc_valid        (csr_exception_o.valid),
  .priv_lvl             (priv_lvl_o),
  .en_translation       (en_translation_o),
  .en_ld_st_translation (en_ld_st_translation_o)
);
