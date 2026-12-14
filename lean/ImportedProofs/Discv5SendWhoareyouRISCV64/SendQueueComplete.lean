import ImportedProofs.Discv5SendWhoareyouRISCV64.SendQueueSchedule

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access)
open Discv5.RISCV64.LinuxRAM
open Discv5.Reseed.RISCV64 (Populated PeerWrite TranslatedMemory ScheduledCopyPath applyHistory applyHistory_regs)
open Discv5.SendPacket.RISCV64
open NativeAction (split_stream history_link)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

/-- Replay every instruction of SendPacket, Action, Zero and both Copy calls
    with the same events. Peer writes survive in chronological order. -/
theorem schedule_queue {p : Placement} {actual : Nat} {base : Address}
    {s t : Machine} {trace : Transcript} {layout : TranslatedMemory} {ordinary : Address → Prop}
    (entry : Entry p actual s base) (done : Completed base s t trace) (live : Populated s)
    (loan : QueuePeerLoan p s base layout ordinary)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = trace.length) :
    ScheduledQueue layout ordinary base s peers trace (applyHistory peers.reverse t) := by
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
    obtain ⟨rfl, rfl⟩ := done.unique action entry canonical
    have shape := (execution_facts action copy entry canonical).2
    have safe := (RISCV64.discv5_send_packet.equal.memorySafety _ _ _ _ _ _ entry canonical).1
    simp only [Transcript.length, Transcript.body, Transcript.copy, List.length_append] at ticks
    obtain ⟨xs6, n, rfl, xs6Len, nLen⟩ := split_stream peers
      ((enterActionTrace s base).length + actionTrace.length + (endpointTrace base).length + cTrace.length + (packetTrace p s base).length + dTrace.length) ((returnTrace s base).length) (by omega)
    obtain ⟨xs5, m, rfl, xs5Len, mLen⟩ := split_stream xs6
      ((enterActionTrace s base).length + actionTrace.length + (endpointTrace base).length + cTrace.length + (packetTrace p s base).length) (dTrace.length) (by omega)
    obtain ⟨xs4, l, rfl, xs4Len, lLen⟩ := split_stream xs5
      ((enterActionTrace s base).length + actionTrace.length + (endpointTrace base).length + cTrace.length) ((packetTrace p s base).length) (by omega)
    obtain ⟨xs3, k, rfl, xs3Len, kLen⟩ := split_stream xs4
      ((enterActionTrace s base).length + actionTrace.length + (endpointTrace base).length) (cTrace.length) (by omega)
    obtain ⟨xs2, j, rfl, xs2Len, jLen⟩ := split_stream xs3
      ((enterActionTrace s base).length + actionTrace.length) ((endpointTrace base).length) (by omega)
    obtain ⟨h, i, rfl, hLen, iLen⟩ := split_stream xs2
      ((enterActionTrace s base).length) (actionTrace.length) (by omega)
    obtain ⟨head, act, afterAction⟩ := queue_start_schedule entry canonical live loan called h i hLen iLen
    let ha := h.reverse
    let hb := i.reverse ++ ha
    let hc := j.reverse ++ hb
    let hd := k.reverse ++ hc
    let he := l.reverse ++ hd
    let hf := m.reverse ++ he
    obtain ⟨toId, atId⟩ := schedule_queue_segment entry afterAction shape safe beforeId
      (fun _ hit => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hit)))
      loan j hb jLen
    obtain ⟨idPath, idState⟩ := schedule_queue_copy entry fits cReady cLoans atId.live cCall loan k hc kLen
    obtain ⟨toData, atData⟩ := schedule_queue_segment entry idState shape safe beforeData
      (fun _ hit => List.mem_append_left _ (List.mem_append_right _ hit)) loan l hd lLen
    obtain ⟨dataPath, dataState⟩ := schedule_queue_copy entry fits dReady dLoans atData.live dCall loan m he mLen
    obtain ⟨last, _⟩ := schedule_queue_segment entry dataState shape safe finish
      (fun _ hit => List.mem_append_right _ hit) loan n hf nLen
    simp only [List.reverse_append]
    refine ScheduledQueue.emitted (a := applyHistory ha (actionStart p s base)) (b := applyHistory hb v)
      (c := applyHistory hc c) (d := applyHistory hd w) (e := applyHistory he d) (f := applyHistory hf x)
      head ?_ ?_ act ?_ toId ?_ ?_ idPath ?_ toData ?_ ?_ dataPath ?_ ?_ ?_
    · rw [applyHistory_regs]; exact ready.pc
    · rw [history_link]; exact action_link ready
    · rw [applyHistory_regs]; exact nonzero
    · rw [applyHistory_regs]; exact cReady.pc
    · rw [history_copy_link]; exact (copy_region_arguments cReady cLoans).2.2
    · rw [applyHistory_regs]; exact cPost.pc
    · rw [applyHistory_regs]; exact dReady.pc
    · rw [history_copy_link]; exact (copy_region_arguments dReady dLoans).2.2
    · rw [applyHistory_regs]; exact dPost.pc
    · simpa only [ha, hb, hc, hd, he, hf, List.append_assoc] using last
    · rw [applyHistory_regs]; exact read_put _ _ _
  · obtain ⟨branch, ending⟩ := dropped_path entry post fits
    have finish := (return_path entry ending).1
    rw [if_neg fits] at output
    have canonical := Completed.dropped first ready.pc (action_link ready) called output.1 branch
      rfl ending.pc finish (read_put _ _ _)
    obtain ⟨rfl, rfl⟩ := done.unique action entry canonical
    have shape := (execution_facts action copy entry canonical).2
    have safe := (RISCV64.discv5_send_packet.equal.memorySafety _ _ _ _ _ _ entry canonical).1
    simp only [Transcript.length, Transcript.body, Transcript.copy, List.length_append,
      List.length_nil, List.length_cons] at ticks
    obtain ⟨xs3, k, rfl, xs3Len, kLen⟩ := split_stream peers
      ((enterActionTrace s base).length + actionTrace.length + 1) ((returnTrace s base).length) (by omega)
    obtain ⟨xs2, j, rfl, xs2Len, jLen⟩ := split_stream xs3
      ((enterActionTrace s base).length + actionTrace.length) (1) (by omega)
    obtain ⟨h, i, rfl, hLen, iLen⟩ := split_stream xs2
      ((enterActionTrace s base).length) (actionTrace.length) (by omega)
    obtain ⟨head, act, afterAction⟩ := queue_start_schedule entry canonical live loan called h i hLen iLen
    let ha := h.reverse
    let hb := i.reverse ++ ha
    let hc := j.reverse ++ hb
    obtain ⟨skip, skipped⟩ := schedule_queue_segment entry afterAction shape safe branch
      (fun _ hit => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hit)))
      loan j hb jLen
    obtain ⟨last, _⟩ := schedule_queue_segment entry skipped shape safe finish
      (fun _ hit => List.mem_append_right _ hit) loan k hc kLen
    refine ScheduledQueue.dropped (a := applyHistory ha (actionStart p s base)) (b := applyHistory hb v)
      (c := applyHistory hc (afterBranch base v 35)) head ?_ ?_ act ?_ skip rfl ?_ ?_ ?_
    · rw [applyHistory_regs]; exact ready.pc
    · rw [history_link]; exact action_link ready
    · rw [applyHistory_regs]; exact output.1
    · rw [applyHistory_regs]; exact ending.pc
    · simpa only [ha, hb, hc, List.reverse_append, List.append_assoc] using last
    · rw [applyHistory_regs]; exact read_put _ _ _

end Discv5.SendWhoareyou.RISCV64
