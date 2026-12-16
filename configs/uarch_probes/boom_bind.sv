// 乱序超标量核通用微架构冲刷、投机唤醒取消、重命名回滚与 LSU/Bypass 探针（BOOM v3 只读 bind 模块，零侵入 RTL）
/* verilator coverage_off */
module BoomRobFlushRollbackProbe(
  input wire       clock,
  input wire       reset,
  input wire       flush_valid,
  input wire [2:0] flush_typ,
  input wire       com_xcpt_valid,
  input wire       lxcpt_valid,
  input wire       csr_replay_valid,
  input wire       commit_rollback,
  input wire       rbk_valid0,
  input wire       br_mispredict,
  input wire       rob_empty
);
  // boom.v3.exu.FlushTypes: xcpt=1, refetch=2, eret=3, next=4
  wire is_flush_xcpt    = flush_valid & (flush_typ == 3'd1);
  wire is_flush_refetch = flush_valid & (flush_typ == 3'd2);
  wire is_flush_eret    = flush_valid & (flush_typ == 3'd3);
  wire is_flush_next    = flush_valid & (flush_typ == 3'd4);
  reg  rbk_d1;
/* verilator coverage_on */
  reg p_rob_flush_xcpt;
  reg p_rob_flush_refetch;
  reg p_rob_flush_eret;
  reg p_rob_flush_next;
  reg p_rob_flush_lsu_xcpt;
  reg p_rob_flush_csr_replay;
  reg p_rob_com_xcpt_nonempty;
  reg p_rob_rollback_single;
  reg p_rob_rollback_multi_cyc;
  reg p_rob_br_mispredict_nonempty;
/* verilator coverage_off */
  always @(posedge clock) begin
    if (reset) begin
      rbk_d1                       <= 1'b0;
      p_rob_flush_xcpt             <= 1'b0;
      p_rob_flush_refetch          <= 1'b0;
      p_rob_flush_eret             <= 1'b0;
      p_rob_flush_next             <= 1'b0;
      p_rob_flush_lsu_xcpt         <= 1'b0;
      p_rob_flush_csr_replay       <= 1'b0;
      p_rob_com_xcpt_nonempty      <= 1'b0;
      p_rob_rollback_single        <= 1'b0;
      p_rob_rollback_multi_cyc     <= 1'b0;
      p_rob_br_mispredict_nonempty <= 1'b0;
    end else begin
      rbk_d1                       <= commit_rollback & rbk_valid0;
      p_rob_flush_xcpt             <= is_flush_xcpt;
      p_rob_flush_refetch          <= is_flush_refetch;
      p_rob_flush_eret             <= is_flush_eret;
      p_rob_flush_next             <= is_flush_next;
      p_rob_flush_lsu_xcpt         <= flush_valid & lxcpt_valid;
      p_rob_flush_csr_replay       <= flush_valid & csr_replay_valid;
      p_rob_com_xcpt_nonempty      <= com_xcpt_valid & ~rob_empty;
      p_rob_rollback_single        <= commit_rollback & rbk_valid0;
      p_rob_rollback_multi_cyc     <= commit_rollback & rbk_valid0 & rbk_d1;
      p_rob_br_mispredict_nonempty <= br_mispredict & ~rob_empty;
    end
  end
endmodule

module BoomRenameRollbackProbe(
  input wire clock,
  input wire reset,
  input wire kill,
  input wire rollback,
  input wire rbk_valid0,
  input wire br_mispredict,
  input wire ren_stall0,
  input wire dis_fire0,
  input wire com_valid0
);
  reg rbk_d1;
/* verilator coverage_on */
  reg p_rename_kill_during_dispatch;
  reg p_rename_br_snpt_recovery;
  reg p_rename_br_recover_with_dispatch;
  reg p_rename_rollback_recovery;
  reg p_rename_rollback_multi_cyc;
  reg p_rename_stall_with_recovery;
  reg p_rename_commit_during_recovery;
/* verilator coverage_off */
  always @(posedge clock) begin
    if (reset) begin
      rbk_d1                            <= 1'b0;
      p_rename_kill_during_dispatch     <= 1'b0;
      p_rename_br_snpt_recovery         <= 1'b0;
      p_rename_br_recover_with_dispatch <= 1'b0;
      p_rename_rollback_recovery        <= 1'b0;
      p_rename_rollback_multi_cyc       <= 1'b0;
      p_rename_stall_with_recovery      <= 1'b0;
      p_rename_commit_during_recovery   <= 1'b0;
    end else begin
      rbk_d1                            <= rollback & rbk_valid0;
      p_rename_kill_during_dispatch     <= kill & dis_fire0;
      p_rename_br_snpt_recovery         <= br_mispredict;
      p_rename_br_recover_with_dispatch <= br_mispredict & dis_fire0;
      p_rename_rollback_recovery        <= rollback & rbk_valid0;
      p_rename_rollback_multi_cyc       <= rollback & rbk_valid0 & rbk_d1;
      p_rename_stall_with_recovery      <= ren_stall0 & (kill | br_mispredict | rollback);
      p_rename_commit_during_recovery   <= com_valid0 & (br_mispredict | kill);
    end
  end
endmodule

module BoomIqSpecCancelProbe(
  input wire clock,
  input wire reset,
  input wire flush_pipeline,
  input wire ld_miss,
  input wire spec_ld_wakeup0,
  input wire iss_valid0,
  input wire dis_valid0,
  input wire br_mispredict,
  input wire event_empty
);
  reg spec_wk_d1;
  reg ld_miss_d1;
/* verilator coverage_on */
  reg p_iq_ld_miss_while_issued;
  reg p_iq_ld_miss_after_spec_wakeup;
  reg p_iq_ld_miss_d1_with_issue;
  reg p_iq_ld_miss_with_dispatch;
  reg p_iq_flush_while_issued;
  reg p_iq_flush_nonempty;
  reg p_iq_br_mispredict_while_issued;
/* verilator coverage_off */
  always @(posedge clock) begin
    if (reset) begin
      spec_wk_d1                      <= 1'b0;
      ld_miss_d1                      <= 1'b0;
      p_iq_ld_miss_while_issued       <= 1'b0;
      p_iq_ld_miss_after_spec_wakeup  <= 1'b0;
      p_iq_ld_miss_d1_with_issue      <= 1'b0;
      p_iq_ld_miss_with_dispatch      <= 1'b0;
      p_iq_flush_while_issued         <= 1'b0;
      p_iq_flush_nonempty             <= 1'b0;
      p_iq_br_mispredict_while_issued <= 1'b0;
    end else begin
      spec_wk_d1                      <= spec_ld_wakeup0;
      ld_miss_d1                      <= ld_miss;
      p_iq_ld_miss_while_issued       <= ld_miss & iss_valid0;
      p_iq_ld_miss_after_spec_wakeup  <= ld_miss & spec_wk_d1;
      p_iq_ld_miss_d1_with_issue      <= ld_miss_d1 & iss_valid0;
      p_iq_ld_miss_with_dispatch      <= ld_miss & dis_valid0;
      p_iq_flush_while_issued         <= flush_pipeline & iss_valid0;
      p_iq_flush_nonempty             <= flush_pipeline & ~event_empty;
      p_iq_br_mispredict_while_issued <= br_mispredict & iss_valid0;
    end
  end
endmodule

module BoomLsuSpecOrderProbe(
  input wire clock,
  input wire reset,
  input wire spec_ld_wakeup0,
  input wire ld_miss,
  input wire lxcpt_valid,
  input wire core_exception,
  input wire ldq_full0,
  input wire stq_full0,
  input wire br_mispredict,
  input wire dmem_s1_kill0,
  input wire dmem_nack0_valid,
  input wire clr_unsafe0_valid
);
  reg spec_wk_d1;
  reg s1_kill_d1;
/* verilator coverage_on */
  reg p_lsu_ld_miss_after_spec_wakeup;
  reg p_lsu_dmem_s1_kill;
  reg p_lsu_dmem_nack_retry;
  reg p_lsu_ld_miss_with_nack;
  reg p_lsu_s1_kill_then_nack;
  reg p_lsu_br_mispredict_with_s1_kill;
  reg p_lsu_xcpt_with_queue_pressure;
  reg p_lsu_clr_unsafe_during_cancel;
/* verilator coverage_off */
  always @(posedge clock) begin
    if (reset) begin
      spec_wk_d1                       <= 1'b0;
      s1_kill_d1                       <= 1'b0;
      p_lsu_ld_miss_after_spec_wakeup  <= 1'b0;
      p_lsu_dmem_s1_kill               <= 1'b0;
      p_lsu_dmem_nack_retry            <= 1'b0;
      p_lsu_ld_miss_with_nack          <= 1'b0;
      p_lsu_s1_kill_then_nack          <= 1'b0;
      p_lsu_br_mispredict_with_s1_kill <= 1'b0;
      p_lsu_xcpt_with_queue_pressure   <= 1'b0;
      p_lsu_clr_unsafe_during_cancel   <= 1'b0;
    end else begin
      spec_wk_d1                       <= spec_ld_wakeup0;
      s1_kill_d1                       <= dmem_s1_kill0;
      p_lsu_ld_miss_after_spec_wakeup  <= ld_miss & spec_wk_d1;
      p_lsu_dmem_s1_kill               <= dmem_s1_kill0;
      p_lsu_dmem_nack_retry            <= dmem_nack0_valid;
      p_lsu_ld_miss_with_nack          <= ld_miss & dmem_nack0_valid;
      p_lsu_s1_kill_then_nack          <= s1_kill_d1 & dmem_nack0_valid;
      p_lsu_br_mispredict_with_s1_kill <= br_mispredict & dmem_s1_kill0;
      p_lsu_xcpt_with_queue_pressure   <= (lxcpt_valid | core_exception) & (ldq_full0 | stq_full0);
      p_lsu_clr_unsafe_during_cancel   <= clr_unsafe0_valid & (ld_miss | br_mispredict | core_exception);
    end
  end
endmodule

module BoomBypassCancelProbe(
  input wire clock,
  input wire reset,
  input wire kill,
  input wire br_mispredict,
  input wire iss_valid0,
  input wire bypass0_valid,
  input wire exe_req0_valid
);
  reg bypass_d1;
  reg bypass_d2;
/* verilator coverage_on */
  reg p_bypass_same_cyc_kill;
  reg p_bypass_same_cyc_mispred;
  reg p_bypass_d1_with_kill;
  reg p_bypass_d2_with_kill;
  reg p_bypass_d1_with_mispred;
  reg p_bypass_with_iss_and_exe;
/* verilator coverage_off */
  always @(posedge clock) begin
    if (reset) begin
      bypass_d1                 <= 1'b0;
      bypass_d2                 <= 1'b0;
      p_bypass_same_cyc_kill    <= 1'b0;
      p_bypass_same_cyc_mispred <= 1'b0;
      p_bypass_d1_with_kill     <= 1'b0;
      p_bypass_d2_with_kill     <= 1'b0;
      p_bypass_d1_with_mispred  <= 1'b0;
      p_bypass_with_iss_and_exe <= 1'b0;
    end else begin
      bypass_d1                 <= bypass0_valid;
      bypass_d2                 <= bypass_d1;
      p_bypass_same_cyc_kill    <= bypass0_valid & kill;
      p_bypass_same_cyc_mispred <= bypass0_valid & br_mispredict;
      p_bypass_d1_with_kill     <= bypass_d1 & kill;
      p_bypass_d2_with_kill     <= bypass_d2 & kill;
      p_bypass_d1_with_mispred  <= bypass_d1 & br_mispredict;
      p_bypass_with_iss_and_exe <= bypass0_valid & iss_valid0 & exe_req0_valid;
    end
  end
endmodule

bind Rob BoomRobFlushRollbackProbe u_isla_boom_rob_probe(
  .clock            (clock),
  .reset            (reset),
  .flush_valid      (io_flush_valid),
  .flush_typ        (io_flush_bits_flush_typ),
  .com_xcpt_valid   (io_com_xcpt_valid),
  .lxcpt_valid      (io_lxcpt_valid),
  .csr_replay_valid (io_csr_replay_valid),
  .commit_rollback  (io_commit_rollback),
  .rbk_valid0       (io_commit_rbk_valids_0),
  .br_mispredict    (io_brupdate_b2_mispredict),
  .rob_empty        (io_empty)
);

bind RenameStage BoomRenameRollbackProbe u_isla_boom_rename_probe(
  .clock         (clock),
  .reset         (reset),
  .kill          (io_kill),
  .rollback      (io_rollback),
  .rbk_valid0    (io_rbk_valids_0),
  .br_mispredict (io_brupdate_b2_mispredict),
  .ren_stall0    (io_ren_stalls_0),
  .dis_fire0     (io_dis_fire_0),
  .com_valid0    (io_com_valids_0)
);

bind IssueUnitCollapsing BoomIqSpecCancelProbe u_isla_boom_iq_probe(
  .clock           (clock),
  .reset           (reset),
  .flush_pipeline  (io_flush_pipeline),
  .ld_miss         (io_ld_miss),
  .spec_ld_wakeup0 (io_spec_ld_wakeup_0_valid),
  .iss_valid0      (io_iss_valids_0),
  .dis_valid0      (io_dis_uops_0_valid),
  .br_mispredict   (io_brupdate_b2_mispredict),
  .event_empty     (io_event_empty)
);

bind LSU BoomLsuSpecOrderProbe u_isla_boom_lsu_probe(
  .clock             (clock),
  .reset             (reset),
  .spec_ld_wakeup0   (io_core_spec_ld_wakeup_0_valid),
  .ld_miss           (io_core_ld_miss),
  .lxcpt_valid       (io_core_lxcpt_valid),
  .core_exception    (io_core_exception),
  .ldq_full0         (io_core_ldq_full_0),
  .stq_full0         (io_core_stq_full_0),
  .br_mispredict     (io_core_brupdate_b2_mispredict),
  .dmem_s1_kill0     (io_dmem_s1_kill_0),
  .dmem_nack0_valid  (io_dmem_nack_0_valid),
  .clr_unsafe0_valid (io_core_clr_unsafe_0_valid)
);

bind RegisterRead BoomBypassCancelProbe u_isla_boom_bypass_probe(
  .clock         (clock),
  .reset         (reset),
  .kill          (io_kill),
  .br_mispredict (io_brupdate_b2_mispredict),
  .iss_valid0    (io_iss_valids_0),
  .bypass0_valid (io_bypass_0_valid),
  .exe_req0_valid(io_exe_reqs_0_valid)
);
