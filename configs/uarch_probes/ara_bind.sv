// 向量协处理器通用微架构状态、多指令并发、危害表、EEW 历史重排与访存冲刷探针
// （Ara 只读 bind 观察模块，零侵入 RTL，覆盖 dispatcher / sequencer / lane / masku / vlsu / sldu）
/* verilator coverage_off */
module AraDispatcherUarchProbe(
  input logic       clk_i,
  input logic       rst_ni,
  input logic       req_valid,
  input logic       req_ready,
  input logic       resp_valid,
  input logic       ara_idle,
  input logic       vstart_nonzero,
  input logic       masked_op,
  input logic       scale_vl,
  input logic       eew_mismatch,
  input logic       seg_op,
  input logic       fof_op,
  input logic       vsew_is_8,
  input logic       vsew_is_16,
  input logic       vsew_is_32,
  input logic       vsew_is_64,
  input logic       vill_set,
  input logic       resp_exc_valid,
  input logic       resp_fof_exc,
  input logic       lsu_ex_flush,
  input logic       lsu_ex_flush_done,
  input logic       core_st_pending,
  input logic       store_pending,
  input logic       load_complete,
  input logic       store_complete,
  input logic       fflags_valid,
  input logic       vxsat_any
);
  wire req_fire = req_valid & req_ready;
  reg  prev_eew8;
/* verilator coverage_on */
  // 分发握手、背压与忙闲状态
  reg p_disp_req_fire;
  reg p_disp_req_backpressure;
  reg p_disp_req_while_busy;
  reg p_disp_resp_valid;
  // 向量上下文与边界形态
  reg p_disp_vstart_nonzero;
  reg p_disp_masked_op;
  reg p_disp_scale_vl;
  reg p_disp_eew_reshuffle;
  reg p_disp_eew8_history_switch;
  reg p_disp_seg_op;
  reg p_disp_fof_op;
  reg p_disp_sew8_fire;
  reg p_disp_sew16_fire;
  reg p_disp_sew32_fire;
  reg p_disp_sew64_fire;
  reg p_disp_vill_active;
  // 异常、冲刷、标量/向量访存保序与标志位
  reg p_disp_resp_exc;
  reg p_disp_resp_fof_exc;
  reg p_disp_lsu_ex_flush;
  reg p_disp_lsu_ex_flush_done;
  reg p_disp_core_vec_store_overlap;
  reg p_disp_load_store_complete;
  reg p_disp_fflags_update;
  reg p_disp_vxsat_update;
/* verilator coverage_off */
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      prev_eew8                     <= 1'b0;
      p_disp_req_fire               <= 1'b0;
      p_disp_req_backpressure       <= 1'b0;
      p_disp_req_while_busy         <= 1'b0;
      p_disp_resp_valid             <= 1'b0;
      p_disp_vstart_nonzero         <= 1'b0;
      p_disp_masked_op              <= 1'b0;
      p_disp_scale_vl               <= 1'b0;
      p_disp_eew_reshuffle          <= 1'b0;
      p_disp_eew8_history_switch    <= 1'b0;
      p_disp_seg_op                 <= 1'b0;
      p_disp_fof_op                 <= 1'b0;
      p_disp_sew8_fire              <= 1'b0;
      p_disp_sew16_fire             <= 1'b0;
      p_disp_sew32_fire             <= 1'b0;
      p_disp_sew64_fire             <= 1'b0;
      p_disp_vill_active            <= 1'b0;
      p_disp_resp_exc               <= 1'b0;
      p_disp_resp_fof_exc           <= 1'b0;
      p_disp_lsu_ex_flush           <= 1'b0;
      p_disp_lsu_ex_flush_done      <= 1'b0;
      p_disp_core_vec_store_overlap <= 1'b0;
      p_disp_load_store_complete    <= 1'b0;
      p_disp_fflags_update          <= 1'b0;
      p_disp_vxsat_update           <= 1'b0;
    end else begin
      if (req_fire) prev_eew8 <= vsew_is_8;
      p_disp_req_fire               <= req_fire;
      p_disp_req_backpressure       <= req_valid & ~req_ready;
      p_disp_req_while_busy         <= req_fire & ~ara_idle;
      p_disp_resp_valid             <= resp_valid;
      p_disp_vstart_nonzero         <= req_fire & vstart_nonzero;
      p_disp_masked_op              <= req_fire & masked_op;
      p_disp_scale_vl               <= req_fire & scale_vl;
      p_disp_eew_reshuffle          <= req_fire & eew_mismatch;
      p_disp_eew8_history_switch    <= req_fire & prev_eew8 & ~vsew_is_8;
      p_disp_seg_op                 <= req_fire & seg_op;
      p_disp_fof_op                 <= req_fire & fof_op;
      p_disp_sew8_fire              <= req_fire & vsew_is_8;
      p_disp_sew16_fire             <= req_fire & vsew_is_16;
      p_disp_sew32_fire             <= req_fire & vsew_is_32;
      p_disp_sew64_fire             <= req_fire & vsew_is_64;
      p_disp_vill_active            <= vill_set;
      p_disp_resp_exc               <= resp_valid & resp_exc_valid;
      p_disp_resp_fof_exc           <= resp_valid & resp_fof_exc;
      p_disp_lsu_ex_flush           <= lsu_ex_flush;
      p_disp_lsu_ex_flush_done      <= lsu_ex_flush_done;
      p_disp_core_vec_store_overlap <= core_st_pending & store_pending;
      p_disp_load_store_complete    <= load_complete | store_complete;
      p_disp_fflags_update          <= fflags_valid;
      p_disp_vxsat_update           <= vxsat_any;
    end
  end
endmodule

module AraSequencerUarchProbe(
  input logic clk_i,
  input logic rst_ni,
  input logic vinsn_any,
  input logic vinsn_multi,
  input logic vinsn_full,
  input logic stall_lanes_desynch,
  input logic hazard_any,
  input logic pe_req_valid,
  input logic pe_req_all_ready,
  input logic alu_done,
  input logic mfpu_done,
  input logic addrgen_ack,
  input logic addrgen_exc,
  input logic addrgen_fof_exc,
  input logic lsu_burst_exc,
  input logic scalar_resp_valid,
  input logic scalar_resp_ready
);
/* verilator coverage_on */
  reg p_seq_vinsn_active;
  reg p_seq_vinsn_concurrent;
  reg p_seq_vinsn_full;
  reg p_seq_lanes_desynch;
  reg p_seq_hazard_active;
  reg p_seq_pe_req_stall;
  reg p_seq_alu_mfpu_overlap;
  reg p_seq_addrgen_ack;
  reg p_seq_addrgen_exc;
  reg p_seq_addrgen_fof_exc;
  reg p_seq_lsu_burst_exc;
  reg p_seq_scalar_resp_fire;
  reg p_seq_scalar_resp_stall;
/* verilator coverage_off */
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      p_seq_vinsn_active      <= 1'b0;
      p_seq_vinsn_concurrent  <= 1'b0;
      p_seq_vinsn_full        <= 1'b0;
      p_seq_lanes_desynch     <= 1'b0;
      p_seq_hazard_active     <= 1'b0;
      p_seq_pe_req_stall      <= 1'b0;
      p_seq_alu_mfpu_overlap  <= 1'b0;
      p_seq_addrgen_ack       <= 1'b0;
      p_seq_addrgen_exc       <= 1'b0;
      p_seq_addrgen_fof_exc   <= 1'b0;
      p_seq_lsu_burst_exc     <= 1'b0;
      p_seq_scalar_resp_fire  <= 1'b0;
      p_seq_scalar_resp_stall <= 1'b0;
    end else begin
      p_seq_vinsn_active      <= vinsn_any;
      p_seq_vinsn_concurrent  <= vinsn_multi;
      p_seq_vinsn_full        <= vinsn_full;
      p_seq_lanes_desynch     <= stall_lanes_desynch;
      p_seq_hazard_active     <= hazard_any & vinsn_any;
      p_seq_pe_req_stall      <= pe_req_valid & ~pe_req_all_ready;
      p_seq_alu_mfpu_overlap  <= alu_done & mfpu_done;
      p_seq_addrgen_ack       <= addrgen_ack;
      p_seq_addrgen_exc       <= addrgen_ack & addrgen_exc;
      p_seq_addrgen_fof_exc   <= addrgen_ack & addrgen_fof_exc;
      p_seq_lsu_burst_exc     <= lsu_burst_exc;
      p_seq_scalar_resp_fire  <= scalar_resp_valid & scalar_resp_ready;
      p_seq_scalar_resp_stall <= scalar_resp_valid & ~scalar_resp_ready;
    end
  end
endmodule

module AraLaneUarchProbe(
  input logic clk_i,
  input logic rst_ni,
  input logic pe_req_valid,
  input logic pe_req_ready,
  input logic alu_done,
  input logic mfpu_done,
  input logic lsu_ex_flush_in,
  input logic lsu_ex_flush_out,
  input logic stu_op_valid,
  input logic stu_op_ready,
  input logic sldu_op_valid,
  input logic sldu_op_ready,
  input logic addrgen_op_valid,
  input logic addrgen_op_ready,
  input logic sldu_res_req,
  input logic sldu_res_gnt,
  input logic ldu_res_req,
  input logic ldu_res_gnt,
  input logic masku_res_req,
  input logic masku_res_gnt,
  input logic mask_valid,
  input logic mask_ready,
  input logic vrgat_req_valid,
  input logic vrgat_req_ready
);
/* verilator coverage_on */
  reg p_lane_req_stall;
  reg p_lane_alu_done;
  reg p_lane_mfpu_done;
  reg p_lane_lsu_flush;
  reg p_lane_stu_stall;
  reg p_lane_sldu_stall;
  reg p_lane_addrgen_stall;
  reg p_lane_vrf_multi_wb_req;
  reg p_lane_vrf_wb_denied;
  reg p_lane_mask_handshake;
  reg p_lane_mask_stall;
  reg p_lane_vrgat_handshake;
/* verilator coverage_off */
  wire [1:0] wb_req_cnt = {1'b0, sldu_res_req} + {1'b0, ldu_res_req} + {1'b0, masku_res_req};
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      p_lane_req_stall        <= 1'b0;
      p_lane_alu_done         <= 1'b0;
      p_lane_mfpu_done        <= 1'b0;
      p_lane_lsu_flush        <= 1'b0;
      p_lane_stu_stall        <= 1'b0;
      p_lane_sldu_stall       <= 1'b0;
      p_lane_addrgen_stall    <= 1'b0;
      p_lane_vrf_multi_wb_req <= 1'b0;
      p_lane_vrf_wb_denied    <= 1'b0;
      p_lane_mask_handshake   <= 1'b0;
      p_lane_mask_stall       <= 1'b0;
      p_lane_vrgat_handshake  <= 1'b0;
    end else begin
      p_lane_req_stall        <= pe_req_valid & ~pe_req_ready;
      p_lane_alu_done         <= alu_done;
      p_lane_mfpu_done        <= mfpu_done;
      p_lane_lsu_flush        <= lsu_ex_flush_in | lsu_ex_flush_out;
      p_lane_stu_stall        <= stu_op_valid & ~stu_op_ready;
      p_lane_sldu_stall       <= sldu_op_valid & ~sldu_op_ready;
      p_lane_addrgen_stall    <= addrgen_op_valid & ~addrgen_op_ready;
      p_lane_vrf_multi_wb_req <= (wb_req_cnt >= 2'd2);
      p_lane_vrf_wb_denied    <= (sldu_res_req & ~sldu_res_gnt)
                               | (ldu_res_req & ~ldu_res_gnt)
                               | (masku_res_req & ~masku_res_gnt);
      p_lane_mask_handshake   <= mask_valid & mask_ready;
      p_lane_mask_stall       <= mask_valid & ~mask_ready;
      p_lane_vrgat_handshake  <= vrgat_req_valid & vrgat_req_ready;
    end
  end
endmodule

module AraMaskuUarchProbe(
  input logic clk_i,
  input logic rst_ni,
  input logic pe_req_valid,
  input logic pe_req_ready,
  input logic scalar_res_valid,
  input logic mask_valid_lane,
  input logic vldu_mask_ready,
  input logic vstu_mask_ready,
  input logic sldu_mask_ready,
  input logic res_req_any,
  input logic res_gnt_any,
  input logic vrgat_valid_any,
  input logic vrgat_ready_any
);
/* verilator coverage_on */
  reg p_masku_req_fire;
  reg p_masku_req_stall;
  reg p_masku_scalar_res;
  reg p_masku_lane_pred;
  reg p_masku_lsu_pred;
  reg p_masku_sldu_pred;
  reg p_masku_wb_stall;
  reg p_masku_vrgat_active;
/* verilator coverage_off */
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      p_masku_req_fire     <= 1'b0;
      p_masku_req_stall    <= 1'b0;
      p_masku_scalar_res   <= 1'b0;
      p_masku_lane_pred    <= 1'b0;
      p_masku_lsu_pred     <= 1'b0;
      p_masku_sldu_pred    <= 1'b0;
      p_masku_wb_stall     <= 1'b0;
      p_masku_vrgat_active <= 1'b0;
    end else begin
      p_masku_req_fire     <= pe_req_valid & pe_req_ready;
      p_masku_req_stall    <= pe_req_valid & ~pe_req_ready;
      p_masku_scalar_res   <= scalar_res_valid;
      p_masku_lane_pred    <= mask_valid_lane;
      p_masku_lsu_pred     <= vldu_mask_ready | vstu_mask_ready;
      p_masku_sldu_pred    <= sldu_mask_ready;
      p_masku_wb_stall     <= res_req_any & ~res_gnt_any;
      p_masku_vrgat_active <= vrgat_valid_any & vrgat_ready_any;
    end
  end
endmodule

module AraVlsuUarchProbe(
  input logic       clk_i,
  input logic       rst_ni,
  input logic       pe_req_valid,
  input logic [1:0] pe_req_ready,
  input logic       core_st_pending,
  input logic       load_complete,
  input logic       store_complete,
  input logic       store_pending,
  input logic       addrgen_ack,
  input logic       addrgen_exc,
  input logic       addrgen_fof_exc,
  input logic       lsu_burst_exc,
  input logic       illegal_load,
  input logic       illegal_store,
  input logic       lsu_ex_flush,
  input logic       mmu_misaligned,
  input logic       mmu_req,
  input logic       mmu_is_store,
  input logic       vldu_mask_ready,
  input logic       vstu_mask_ready
);
/* verilator coverage_on */
  reg p_vlsu_ld_stall;
  reg p_vlsu_st_stall;
  reg p_vlsu_load_complete;
  reg p_vlsu_store_complete;
  reg p_vlsu_store_ordering;
  reg p_vlsu_addrgen_exc;
  reg p_vlsu_fof_exc;
  reg p_vlsu_burst_exc;
  reg p_vlsu_illegal_ld_st;
  reg p_vlsu_ex_flush;
  reg p_vlsu_mmu_misaligned;
  reg p_vlsu_mmu_ld_st;
  reg p_vlsu_masked_ld_st;
/* verilator coverage_off */
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      p_vlsu_ld_stall       <= 1'b0;
      p_vlsu_st_stall       <= 1'b0;
      p_vlsu_load_complete  <= 1'b0;
      p_vlsu_store_complete <= 1'b0;
      p_vlsu_store_ordering <= 1'b0;
      p_vlsu_addrgen_exc    <= 1'b0;
      p_vlsu_fof_exc        <= 1'b0;
      p_vlsu_burst_exc      <= 1'b0;
      p_vlsu_illegal_ld_st  <= 1'b0;
      p_vlsu_ex_flush       <= 1'b0;
      p_vlsu_mmu_misaligned <= 1'b0;
      p_vlsu_mmu_ld_st      <= 1'b0;
      p_vlsu_masked_ld_st   <= 1'b0;
    end else begin
      p_vlsu_ld_stall       <= pe_req_valid & ~pe_req_ready[0];
      p_vlsu_st_stall       <= pe_req_valid & ~pe_req_ready[1];
      p_vlsu_load_complete  <= load_complete;
      p_vlsu_store_complete <= store_complete;
      p_vlsu_store_ordering <= core_st_pending & store_pending;
      p_vlsu_addrgen_exc    <= addrgen_ack & addrgen_exc;
      p_vlsu_fof_exc        <= addrgen_ack & addrgen_fof_exc;
      p_vlsu_burst_exc      <= lsu_burst_exc;
      p_vlsu_illegal_ld_st  <= illegal_load | illegal_store;
      p_vlsu_ex_flush       <= lsu_ex_flush;
      p_vlsu_mmu_misaligned <= mmu_misaligned;
      p_vlsu_mmu_ld_st      <= mmu_req & mmu_is_store;
      p_vlsu_masked_ld_st   <= vldu_mask_ready | vstu_mask_ready;
    end
  end
endmodule

module AraSlduUarchProbe(
  input logic clk_i,
  input logic rst_ni,
  input logic pe_req_valid,
  input logic pe_req_ready,
  input logic queue_full,
  input logic issue_valid,
  input logic commit_valid,
  input logic op_valid_any,
  input logic op_ready_any,
  input logic res_req_any,
  input logic res_gnt_any,
  input logic red_valid_any,
  input logic mask_valid_any,
  input logic mask_ready
);
/* verilator coverage_on */
  reg p_sldu_req_fire;
  reg p_sldu_req_stall;
  reg p_sldu_queue_full;
  reg p_sldu_issue_commit_overlap;
  reg p_sldu_op_stall;
  reg p_sldu_wb_stall;
  reg p_sldu_red_active;
  reg p_sldu_masked_active;
/* verilator coverage_off */
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      p_sldu_req_fire             <= 1'b0;
      p_sldu_req_stall            <= 1'b0;
      p_sldu_queue_full           <= 1'b0;
      p_sldu_issue_commit_overlap <= 1'b0;
      p_sldu_op_stall             <= 1'b0;
      p_sldu_wb_stall             <= 1'b0;
      p_sldu_red_active           <= 1'b0;
      p_sldu_masked_active        <= 1'b0;
    end else begin
      p_sldu_req_fire             <= pe_req_valid & pe_req_ready;
      p_sldu_req_stall            <= pe_req_valid & ~pe_req_ready;
      p_sldu_queue_full           <= queue_full;
      p_sldu_issue_commit_overlap <= issue_valid & commit_valid;
      p_sldu_op_stall             <= op_valid_any & ~op_ready_any;
      p_sldu_wb_stall             <= res_req_any & ~res_gnt_any;
      p_sldu_red_active           <= red_valid_any;
      p_sldu_masked_active        <= mask_valid_any & mask_ready;
    end
  end
endmodule

bind ara_dispatcher AraDispatcherUarchProbe u_isla_disp_probe(
  .clk_i             (clk_i),
  .rst_ni            (rst_ni),
  .req_valid         (ara_req_valid_o),
  .req_ready         (ara_req_ready_i),
  .resp_valid        (ara_resp_valid_i),
  .ara_idle          (ara_idle_i),
  .vstart_nonzero    (|ara_req_o.vstart),
  .masked_op         (~ara_req_o.vm),
  .scale_vl          (ara_req_o.scale_vl),
  .eew_mismatch      (ara_req_o.use_vs1 & (ara_req_o.eew_vs1 != ara_req_o.old_eew_vs1)),
  .seg_op            (|ara_req_o.nf),
  .fof_op            (ara_req_o.fault_only_first),
  .vsew_is_8         (ara_req_o.vtype.vsew == rvv_pkg::EW8),
  .vsew_is_16        (ara_req_o.vtype.vsew == rvv_pkg::EW16),
  .vsew_is_32        (ara_req_o.vtype.vsew == rvv_pkg::EW32),
  .vsew_is_64        (ara_req_o.vtype.vsew == rvv_pkg::EW64),
  .vill_set          (csr_vtype_q.vill),
  .resp_exc_valid    (ara_resp_i.exception.valid),
  .resp_fof_exc      (ara_resp_i.fof_exception),
  .lsu_ex_flush      (lsu_ex_flush_o),
  .lsu_ex_flush_done (lsu_ex_flush_done_i),
  .core_st_pending   (core_st_pending_o),
  .store_pending     (store_pending_i),
  .load_complete     (load_complete_i),
  .store_complete    (store_complete_i),
  .fflags_valid      (|fflags_ex_valid_i),
  .vxsat_any         (|vxsat_flag_i)
);

bind ara_sequencer AraSequencerUarchProbe u_isla_seq_probe(
  .clk_i               (clk_i),
  .rst_ni              (rst_ni),
  .vinsn_any           (|vinsn_running_q),
  .vinsn_multi         (|(vinsn_running_q & (vinsn_running_q - 1'b1))),
  .vinsn_full          (vinsn_running_full),
  .stall_lanes_desynch (stall_lanes_desynch),
  .hazard_any          (|global_hazard_table_o),
  .pe_req_valid        (pe_req_valid_o),
  .pe_req_all_ready    (&pe_req_ready_i),
  .alu_done            (alu_vinsn_done_i),
  .mfpu_done           (mfpu_vinsn_done_i),
  .addrgen_ack         (addrgen_ack_i),
  .addrgen_exc         (addrgen_exception_i.valid),
  .addrgen_fof_exc     (addrgen_fof_exception_i),
  .lsu_burst_exc       (lsu_current_burst_exception_i),
  .scalar_resp_valid   (pe_scalar_resp_valid_i),
  .scalar_resp_ready   (pe_scalar_resp_ready_o)
);

bind lane AraLaneUarchProbe u_isla_lane_probe(
  .clk_i            (clk_i),
  .rst_ni           (rst_ni),
  .pe_req_valid     (pe_req_valid_i),
  .pe_req_ready     (pe_req_ready_o),
  .alu_done         (alu_vinsn_done_o),
  .mfpu_done        (mfpu_vinsn_done_o),
  .lsu_ex_flush_in  (lsu_ex_flush_i),
  .lsu_ex_flush_out (lsu_ex_flush_o),
  .stu_op_valid     (stu_operand_valid_o),
  .stu_op_ready     (stu_operand_ready_i),
  .sldu_op_valid    (sldu_operand_valid_o),
  .sldu_op_ready    (sldu_operand_ready_i),
  .addrgen_op_valid (addrgen_operand_valid_o),
  .addrgen_op_ready (addrgen_operand_ready_i),
  .sldu_res_req     (sldu_result_req_i),
  .sldu_res_gnt     (sldu_result_gnt_o),
  .ldu_res_req      (ldu_result_req_i),
  .ldu_res_gnt      (ldu_result_gnt_o),
  .masku_res_req    (masku_result_req_i),
  .masku_res_gnt    (masku_result_gnt_o),
  .mask_valid       (mask_valid_i),
  .mask_ready       (mask_ready_o),
  .vrgat_req_valid  (masku_vrgat_req_valid_i),
  .vrgat_req_ready  (masku_vrgat_req_ready_o)
);

bind masku AraMaskuUarchProbe u_isla_masku_probe(
  .clk_i            (clk_i),
  .rst_ni           (rst_ni),
  .pe_req_valid     (pe_req_valid_i),
  .pe_req_ready     (pe_req_ready_o),
  .scalar_res_valid (result_scalar_valid_o),
  .mask_valid_lane  (mask_valid_lane_o),
  .vldu_mask_ready  (vldu_mask_ready_i),
  .vstu_mask_ready  (vstu_mask_ready_i),
  .sldu_mask_ready  (sldu_mask_ready_i),
  .res_req_any      (|masku_result_req_o),
  .res_gnt_any      (|masku_result_gnt_i),
  .vrgat_valid_any  (|masku_vrgat_req_valid_o),
  .vrgat_ready_any  (|masku_vrgat_req_ready_i)
);

bind vlsu AraVlsuUarchProbe u_isla_vlsu_probe(
  .clk_i           (clk_i),
  .rst_ni          (rst_ni),
  .pe_req_valid    (pe_req_valid_i),
  .pe_req_ready    (pe_req_ready_o),
  .core_st_pending (core_st_pending_i),
  .load_complete   (load_complete_o),
  .store_complete  (store_complete_o),
  .store_pending   (store_pending_o),
  .addrgen_ack     (addrgen_ack_o),
  .addrgen_exc     (addrgen_exception_o.valid),
  .addrgen_fof_exc (addrgen_fof_exception_o),
  .lsu_burst_exc   (lsu_current_burst_exception_o),
  .illegal_load    (addrgen_illegal_load),
  .illegal_store   (addrgen_illegal_store),
  .lsu_ex_flush    (lsu_ex_flush_i),
  .mmu_misaligned  (mmu_misaligned_ex_o),
  .mmu_req         (mmu_req_o),
  .mmu_is_store    (mmu_is_store_o),
  .vldu_mask_ready (vldu_mask_ready_o),
  .vstu_mask_ready (vstu_mask_ready_o)
);

bind sldu AraSlduUarchProbe u_isla_sldu_probe(
  .clk_i          (clk_i),
  .rst_ni         (rst_ni),
  .pe_req_valid   (pe_req_valid_i),
  .pe_req_ready   (pe_req_ready_o),
  .queue_full     (vinsn_queue_full),
  .issue_valid    (vinsn_issue_valid_q),
  .commit_valid   (vinsn_commit_valid),
  .op_valid_any   (|sldu_operand_valid_i),
  .op_ready_any   (|sldu_operand_ready_o),
  .res_req_any    (|sldu_result_req_o),
  .res_gnt_any    (|sldu_result_gnt_i),
  .red_valid_any  (|sldu_red_valid_o),
  .mask_valid_any (|mask_valid_i),
  .mask_ready     (mask_ready_o)
);
