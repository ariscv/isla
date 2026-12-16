// 乱序超标量核通用微架构冲刷、投机唤醒取消与重命名/LSQ 回滚探针（XiangShan 只读 bind 模块，零侵入 RTL）
/* verilator coverage_off */
module XsFtqRobUarchProbe(
  input wire clock,
  input wire reset,
  input wire flush_valid,
  input wire flush_level,
  input wire flush_satp,
  input wire wb0_flush_pipe,
  input wire is_walk,
  input wire walk_v0,
  input wire walk_v1,
  input wire walk_v3
);
/* verilator coverage_on */
  reg p_rob_flush_level0;
  reg p_rob_flush_level1;
  reg p_rob_flush_pipe;
  reg p_rob_flush_satp;
  reg p_rob_walk_single;
  reg p_rob_walk_multi;
  reg p_rob_walk_deep;
/* verilator coverage_off */
  always @(posedge clock) begin
    if (reset) begin
      p_rob_flush_level0 <= 1'b0;
      p_rob_flush_level1 <= 1'b0;
      p_rob_flush_pipe   <= 1'b0;
      p_rob_flush_satp   <= 1'b0;
      p_rob_walk_single  <= 1'b0;
      p_rob_walk_multi   <= 1'b0;
      p_rob_walk_deep    <= 1'b0;
    end else begin
      p_rob_flush_level0 <= flush_valid & ~flush_level;
      p_rob_flush_level1 <= flush_valid & flush_level;
      p_rob_flush_pipe   <= flush_valid & wb0_flush_pipe;
      p_rob_flush_satp   <= flush_valid & flush_satp;
      p_rob_walk_single  <= is_walk & walk_v0;
      p_rob_walk_multi   <= is_walk & walk_v0 & walk_v1;
      p_rob_walk_deep    <= is_walk & walk_v3;
    end
  end
endmodule

module XsRegCacheCancelProbe(
  input wire clock,
  input wire reset,
  input wire ld0_cancel,
  input wire ld1_cancel,
  input wire ld2_cancel,
  input wire og0_c0,
  input wire og0_c2,
  input wire og0_c4,
  input wire ren0,
  input wire ren1,
  input wire ren2,
  input wire ren3,
  input wire ren4,
  input wire ren5,
  input wire ren6,
  input wire ren7,
  input wire memrc_v0,
  input wire memrc_v1,
  input wire memrc_v2,
  input wire memrc_v3,
  input wire wk_iq0,
  input wire wk_iq1
);
  wire ld_cancel_any = ld0_cancel | ld1_cancel | ld2_cancel;
  wire og0_cancel_any = og0_c0 | og0_c2 | og0_c4;
  wire rc_ren_any = ren0 | ren1 | ren2 | ren3 | ren4 | ren5 | ren6 | ren7;
  wire memrc_live = memrc_v0 | memrc_v1 | memrc_v2 | memrc_v3;
  reg ld_cancel_d1;
  reg ld_cancel_d2;
  reg ld_cancel_d3;
/* verilator coverage_on */
  reg p_rc_ld_cancel_same_cyc_ren;
  reg p_rc_ld_cancel_d1_ren;
  reg p_rc_ld_cancel_d2_ren;
  reg p_rc_ld_cancel_d3_ren;
  reg p_rc_ld_cancel_memrc_live;
  reg p_rc_ld_cancel_with_iq_wakeup;
  reg p_rc_og0_cancel_with_ren;
/* verilator coverage_off */
  always @(posedge clock) begin
    if (reset) begin
      ld_cancel_d1                  <= 1'b0;
      ld_cancel_d2                  <= 1'b0;
      ld_cancel_d3                  <= 1'b0;
      p_rc_ld_cancel_same_cyc_ren   <= 1'b0;
      p_rc_ld_cancel_d1_ren         <= 1'b0;
      p_rc_ld_cancel_d2_ren         <= 1'b0;
      p_rc_ld_cancel_d3_ren         <= 1'b0;
      p_rc_ld_cancel_memrc_live     <= 1'b0;
      p_rc_ld_cancel_with_iq_wakeup <= 1'b0;
      p_rc_og0_cancel_with_ren      <= 1'b0;
    end else begin
      ld_cancel_d1                  <= ld_cancel_any;
      ld_cancel_d2                  <= ld_cancel_d1;
      ld_cancel_d3                  <= ld_cancel_d2;
      p_rc_ld_cancel_same_cyc_ren   <= ld_cancel_any & rc_ren_any;
      p_rc_ld_cancel_d1_ren         <= ld_cancel_d1 & rc_ren_any;
      p_rc_ld_cancel_d2_ren         <= ld_cancel_d2 & rc_ren_any;
      p_rc_ld_cancel_d3_ren         <= ld_cancel_d3 & rc_ren_any;
      p_rc_ld_cancel_memrc_live     <= ld_cancel_any & memrc_live;
      p_rc_ld_cancel_with_iq_wakeup <= ld_cancel_any & (wk_iq0 | wk_iq1);
      p_rc_og0_cancel_with_ren      <= og0_cancel_any & rc_ren_any;
    end
  end
endmodule

module XsIqCancelProbe(
  input wire clock,
  input wire reset,
  input wire flush_valid,
  input wire ld0_cancel,
  input wire ld1_cancel,
  input wire ld2_cancel,
  input wire wakeup_out,
  input wire valid0,
  input wire valid1,
  input wire issued0,
  input wire issued1,
  input wire can_issue0,
  input wire can_issue1
);
  wire ld_cancel = ld0_cancel | ld1_cancel | ld2_cancel;
  wire any_issued = issued0 | issued1;
  wire any_can_issue = can_issue0 | can_issue1;
/* verilator coverage_on */
  reg p_iq_ld_cancel_while_issued;
  reg p_iq_ld_cancel_while_can_issue;
  reg p_iq_ld_cancel_with_wakeup;
  reg p_iq_flush_while_issued;
  reg p_iq_flush_multi_entry;
/* verilator coverage_off */
  always @(posedge clock) begin
    if (reset) begin
      p_iq_ld_cancel_while_issued    <= 1'b0;
      p_iq_ld_cancel_while_can_issue <= 1'b0;
      p_iq_ld_cancel_with_wakeup     <= 1'b0;
      p_iq_flush_while_issued        <= 1'b0;
      p_iq_flush_multi_entry         <= 1'b0;
    end else begin
      p_iq_ld_cancel_while_issued    <= ld_cancel & any_issued;
      p_iq_ld_cancel_while_can_issue <= ld_cancel & any_can_issue;
      p_iq_ld_cancel_with_wakeup     <= ld_cancel & wakeup_out;
      p_iq_flush_while_issued        <= flush_valid & any_issued;
      p_iq_flush_multi_entry         <= flush_valid & valid0 & valid1;
    end
  end
endmodule

module XsRenameLsqRollbackProbe(
  input wire clock,
  input wire reset,
  input wire redirect_valid,
  input wire redirect_ctrl,
  input wire redirect_memvio,
  input wire use_snpt,
  input wire is_walk,
  input wire walk_v0,
  input wire walk_v2
);
/* verilator coverage_on */
  reg p_rename_redirect_ctrl;
  reg p_rename_redirect_memvio;
  reg p_rename_snpt_recovery;
  reg p_rename_walk_recovery;
  reg p_rename_walk_multi;
/* verilator coverage_off */
  always @(posedge clock) begin
    if (reset) begin
      p_rename_redirect_ctrl   <= 1'b0;
      p_rename_redirect_memvio <= 1'b0;
      p_rename_snpt_recovery   <= 1'b0;
      p_rename_walk_recovery   <= 1'b0;
      p_rename_walk_multi      <= 1'b0;
    end else begin
      p_rename_redirect_ctrl   <= redirect_valid & redirect_ctrl;
      p_rename_redirect_memvio <= redirect_valid & redirect_memvio;
      p_rename_snpt_recovery   <= redirect_valid & use_snpt;
      p_rename_walk_recovery   <= is_walk & walk_v0;
      p_rename_walk_multi      <= is_walk & walk_v2;
    end
  end
endmodule

bind Rob XsFtqRobUarchProbe u_isla_rob_probe(
  .clock          (clock),
  .reset          (reset),
  .flush_valid    (out_flushOut_valid),
  .flush_level    (out_flushOut_bits_level),
  .flush_satp     (out_flushOut_bits_satpFlush),
  .wb0_flush_pipe (in_writeback_0_bits_flushPipe),
  .is_walk        (out_commits_isWalk),
  .walk_v0        (out_commits_walkValid_0),
  .walk_v1        (out_commits_walkValid_1),
  .walk_v3        (out_commits_walkValid_3)
);

bind RegCacheTagTable XsRegCacheCancelProbe u_isla_rc_probe(
  .clock      (clock),
  .reset      (reset),
  .ld0_cancel (io_ldCancel_0_ld2Cancel),
  .ld1_cancel (io_ldCancel_1_ld2Cancel),
  .ld2_cancel (io_ldCancel_2_ld2Cancel),
  .og0_c0     (io_og0Cancel_0),
  .og0_c2     (io_og0Cancel_2),
  .og0_c4     (io_og0Cancel_4),
  .ren0       (io_readPorts_0_ren),
  .ren1       (io_readPorts_1_ren),
  .ren2       (io_readPorts_2_ren),
  .ren3       (io_readPorts_3_ren),
  .ren4       (io_readPorts_4_ren),
  .ren5       (io_readPorts_5_ren),
  .ren6       (io_readPorts_6_ren),
  .ren7       (io_readPorts_7_ren),
  .memrc_v0   (_MemRCTagTable_io_validVec_0),
  .memrc_v1   (_MemRCTagTable_io_validVec_1),
  .memrc_v2   (_MemRCTagTable_io_validVec_2),
  .memrc_v3   (_MemRCTagTable_io_validVec_3),
  .wk_iq0     (io_wakeupFromIQ_0_valid),
  .wk_iq1     (io_wakeupFromIQ_1_valid)
);

bind IssueQueueAluMul XsIqCancelProbe u_isla_iq_probe(
  .clock      (clock),
  .reset      (reset),
  .flush_valid(io_flush_valid),
  .ld0_cancel (io_ldCancel_0_ld2Cancel),
  .ld1_cancel (io_ldCancel_1_ld2Cancel),
  .ld2_cancel (io_ldCancel_2_ld2Cancel),
  .wakeup_out (io_wakeupToIQ_0_valid),
  .valid0     (io_validVec_0),
  .valid1     (io_validVec_1),
  .issued0    (io_issuedVec_0),
  .issued1    (io_issuedVec_1),
  .can_issue0 (io_canIssueVec_0),
  .can_issue1 (io_canIssueVec_1)
);

bind Rename XsRenameLsqRollbackProbe u_isla_rename_probe(
  .clock           (clock),
  .reset           (reset),
  .redirect_valid  (io_redirect_valid),
  .redirect_ctrl   (io_redirect_bits_debugIsCtrl),
  .redirect_memvio (io_redirect_bits_debugIsMemVio),
  .use_snpt        (io_snpt_useSnpt),
  .is_walk         (io_rabCommits_isWalk),
  .walk_v0         (io_rabCommits_walkValid_0),
  .walk_v2         (io_rabCommits_walkValid_2)
);
