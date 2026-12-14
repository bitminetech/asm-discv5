import ImportedProofs.Discv5SendWhoareyouRISCV64.SendActionLive

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement pushState patchWord)
open Discv5.RISCV64.LinuxRAM
open Discv5.Reseed.RISCV64 (Populated put_populated)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

open Discv5.SendPacket.RISCV64
open Discv5.Bucket.RISCV64 (Access)
open Discv5.LogDistance.RISCV64 (link)

theorem queue_segment_live {p : Placement} {actual : Nat} {base : Address}
    {s u v t : Machine} {events : List Access} {trace : Transcript}
    (entry : Entry p actual s base) (done : Completed base s t trace)
    (state : QueueState p s u) (body : BodyReplay base (link s) u events v)
    (part : ∀ e ∈ events, e ∈ trace.body) :
    CertifiedQueueBody p s base (link s) u events v ∧ QueueState p s v := by
  have shape := (execution_facts RISCV64.discv5_action.equal RISCV64.discv5_copy.equal entry done).2
  have safe := (RISCV64.discv5_send_packet.equal.memorySafety p actual s base t trace entry done).1
  exact certify_queue_body entry state body
    (fun e hit => safe.1 e (part e hit))
    (fun e hit => queue_body_words_aligned entry shape e (part e hit))

theorem queue_after_action {p : Placement} {actual : Nat} {base : Address}
    {s u t : Machine} {trace : Transcript}
    (entry : Entry p actual s base) (done : Completed base s t trace) (live : Populated s)
    (action : Discv5.Action.RISCV64.Completed (actionPC base) (actionStart p s base) u trace.action) :
    QueueState p s u := by
  have shape := (execution_facts RISCV64.discv5_action.equal RISCV64.discv5_copy.equal entry done).2
  have first := (prepare_action entry).1
  have ready := (queue_segment_live entry done ⟨.refl p s, live⟩ first (by
    intro e h
    simp only [Transcript.body, shape.start, List.mem_append]
    exact .inl (.inl (.inl h)))).2
  exact ⟨action_frame entry (action_returned RISCV64.discv5_action.equal entry action),
    action_live (action_entry entry) action ready.live⟩

private theorem copied_live {p : Discv5.Copy.RISCV64.Placement}
    {base : Address} {s t : Machine} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Discv5.Copy.RISCV64.Entry p base s)
    (run : Discv5.Copy.RISCV64.Call base s t events) (live : Populated s) :
    Populated t := by
  rw [Discv5.Reseed.RISCV64.actual_copy_plan entry run]
  exact Discv5.Reseed.RISCV64.copy_loop_populated _ _ _ _ _ _ _ live

/-- The actual nested queue invocation preserves a concrete integer register
    file on both the full-buffer and emitted-datagram paths. -/
theorem queue_completed_live {p : Placement} {actual : Nat} {base : Address}
    {s t : Machine} {trace : Transcript}
    (entry : Entry p actual s base) (done : Completed base s t trace) (live : Populated s) :
    Populated t := by
  classical
  have action : CheckedAction := RISCV64.discv5_action.equal
  have copy : CheckedCopy := RISCV64.discv5_copy.equal
  obtain ⟨first, ready⟩ := prepare_action entry
  obtain ⟨v, actionTrace, called, _, post⟩ := action_run action entry
  have output := action_invocation_result entry post
  by_cases fits : Fits p s
  · obtain ⟨c, beforeId, cReady, regs, saved, _⟩ := prepare_endpoint_copy entry post fits
    have cLoans := endpoint_loans entry fits
    obtain ⟨w, cTrace, cCall, _, cPost⟩ := invoke_copy copy entry fits cReady cLoans
    obtain ⟨d, beforeData, dReady, stackD, _⟩ := prepare_packet_copy entry fits regs saved cPost
    have dLoans := data_loans entry fits
    obtain ⟨x, dTrace, dCall, _, dPost⟩ := invoke_copy copy entry fits dReady dLoans
    rw [if_pos fits] at output
    have nonzero : v.regs.get? .x10 ≠ some 0#64 :=
      fun eq => nonzero_action_output entry fits (Option.some.inj (output.1.symm.trans eq))
    have returns : ReturnReady p s x base :=
      ⟨dPost.pc, dPost.sp, dPost.frame, dPost.stack entry fits dLoans stackD⟩
    have finish := (return_path entry returns).1
    have canonical := Completed.emitted first ready.pc (action_link ready) called nonzero beforeId
      cReady.pc (copy_region_arguments cReady cLoans).2.2 cCall beforeData dReady.pc
      (copy_region_arguments dReady dLoans).2.2 dCall finish (read_put _ _ _)
    have afterAction := queue_after_action entry canonical live called
    have atId := (queue_segment_live entry canonical afterAction beforeId (by
      intro e hit
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hit)))).2
    have wLive := copied_live (Discv5.SendPacket.RISCV64.copy_entry entry fits cReady cLoans) cCall atId.live
    have atData := (queue_segment_live entry canonical ⟨cPost.frame, wLive⟩ beforeData (by
      intro e hit
      exact List.mem_append_left _ (List.mem_append_right _ hit))).2
    have xLive := copied_live (Discv5.SendPacket.RISCV64.copy_entry entry fits dReady dLoans) dCall atData.live
    rw [(done.unique action entry canonical).1]
    exact (queue_segment_live entry canonical ⟨dPost.frame, xLive⟩ finish
      (fun _ hit => List.mem_append_right _ hit)).2.live
  · obtain ⟨branch, ending⟩ := dropped_path entry post fits
    have finish := (return_path entry ending).1
    rw [if_neg fits] at output
    have canonical := Completed.dropped first ready.pc (action_link ready) called output.1 branch
      rfl ending.pc finish (read_put _ _ _)
    have afterAction := queue_after_action entry canonical live called
    have rejected := (queue_segment_live entry canonical afterAction branch (by
      intro e hit
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hit)))).2
    rw [(done.unique action entry canonical).1]
    exact (queue_segment_live entry canonical rejected finish
      (fun _ hit => List.mem_append_right _ hit)).2.live

end Discv5.SendWhoareyou.RISCV64
