import ImportedProofs.Discv5SendWhoareyouRISCV64.SendActionChild

namespace Discv5.SendWhoareyou.RISCV64.NativeAction

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement Access observe view)
open Discv5.RISCV64.LinuxRAM
open Discv5.Action.RISCV64
open Discv5.SendPacket.RISCV64 (actionPC action_entry actionStart)
open Discv5.SetEndpoint.RISCV64 (decodeGPR)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite applyHistory applyPeer applyHistory_regs)

set_option maxRecDepth 17000
set_option maxHeartbeats 3800000

open Discv5.SendPacket.RISCV64 (prepare_action action_writes action_memory_values SafeWordEvents)
open Discv5.LogDistance.RISCV64 (link)

/-- Interleave exterior writes while Action reserves a slot, clears the new
    record with Zero, writes its header and returns to SendPacket. -/
theorem schedule_accepted {p : Placement} {initial : Machine} {actual : Nat} {root : Address}
    {layout : TranslatedMemory} {ordinary : Address → Prop}
    (entry : Discv5.SendPacket.RISCV64.Entry p actual initial root)
    (loan : QueuePeerLoan p initial root layout ordinary)
    {s : Machine} (start : s = actionStart p initial root)
    (state : QueueState p initial s)
    (fits : size s ≤ available p s)
    (safe : SafeWordEvents p initial root (canonicalTrace p s (actionPC root)).body)
    (peers past : List (Option (PeerWrite layout ordinary)))
    (ticks : peers.length = (canonicalTrace p s (actionPC root)).length) :
    ∃ t, Completed (actionPC root) s t (canonicalTrace p s (actionPC root)) ∧
      Scheduled layout ordinary (actionPC root) (applyHistory past s) peers
        (canonicalTrace p s (actionPC root)) (applyHistory (peers.reverse ++ past) t) ∧
      QueueState p initial t := by
  subst s
  let s := actionStart p initial root
  let base := actionPC root
  have child := action_entry entry
  have callee := RISCV64.discv5_zero.equal
  obtain ⟨v, enteredFrame, zero, done, _⟩ := successful_run callee child fits
  obtain ⟨first, frame⟩ := prelude child
  have invoke := (reserve_action child frame fits).1
  obtain ⟨emit, finishFrame⟩ := emit_record callee child enteredFrame fits zero
  have finish := (return_path child (appended_ready callee child enteredFrame fits zero finishFrame)).1
  have aligned := action_aligned child
  refine ⟨_, done, ?_⟩
  simp only [canonicalTrace, if_pos fits, Transcript.length, Transcript.body, Transcript.child,
    List.length_append] at ticks safe aligned ⊢
  let left := firstTrace p s base ++ reserveTrace p s base
  let right := emitTrace p s base ++ returnTrace s base
  have count : peers.length = left.length + (childTrace p s base).length + right.length := by
    simp only [left, right, List.length_append, s, base]; omega
  obtain ⟨early, tail, rfl, earlyLen, tailLen⟩ :=
    split_stream peers (left.length + (childTrace p s base).length) right.length count
  obtain ⟨head, middle, rfl, headLen, middleLen⟩ :=
    split_stream early left.length (childTrace p s base).length earlyLen
  obtain ⟨ran, pushed⟩ := schedule_replay entry loan state (first.append invoke)
    (fun e h => safe e (List.mem_append_left _ h))
    (fun e h => aligned e (List.mem_append_left _ h)) head past headLen
  have zeroEntry := zero_entry child enteredFrame fits
  have zeroRun := schedule_zero zeroEntry zero (zero_loan entry loan fits)
    middle (head.reverse ++ past) middleLen
  have full := zero_live zeroEntry zero pushed.live
  have vState : QueueState p initial v := ⟨embed_frame entry (child_frame callee child enteredFrame fits zero), full⟩
  obtain ⟨after, result⟩ := schedule_replay entry loan vState (emit.append finish)
    (fun e h => safe e (List.mem_append_right _ h))
    (fun e h => aligned e (List.mem_append_right _ h)) tail (middle.reverse ++ (head.reverse ++ past)) tailLen
  refine ⟨?_, result⟩
  simp only [List.reverse_append, List.append_assoc] at after ⊢
  rw [← List.append_assoc head middle tail]
  refine Scheduled.appended
    (u := applyHistory (head.reverse ++ past) (entered p s base))
    (v := applyHistory (middle.reverse ++ (head.reverse ++ past)) v) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [history_link]; exact ran
  · rw [applyHistory_regs]; exact entered_pc _ _ _
  · rw [history_zero_link]; exact inner_link _ _ _
  · rw [history_zero_link]; exact zeroRun
  · rw [applyHistory_regs, history_zero_link]; exact zero.2
  · rw [history_link]; exact after
  · rw [applyHistory_regs, history_link]; exact return_pc _ _ _

theorem schedule_action {p : Placement} {initial t : Machine} {actual : Nat} {root : Address}
    {layout : TranslatedMemory} {ordinary : Address → Prop} {trace : Transcript}
    (entry : Discv5.SendPacket.RISCV64.Entry p actual initial root)
    (loan : QueuePeerLoan p initial root layout ordinary)
    (state : QueueState p initial (actionStart p initial root))
    (done : Completed (actionPC root) (actionStart p initial root) t trace)
    (safe : SafeWordEvents p initial root trace.body)
    (peers past : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = trace.length) :
    Scheduled layout ordinary (actionPC root) (applyHistory past (actionStart p initial root)) peers
      trace (applyHistory (peers.reverse ++ past) t) ∧ QueueState p initial t := by
  have child := action_entry entry
  obtain ⟨_, run, _⟩ := canonical RISCV64.discv5_zero.equal child
  obtain ⟨_, rfl⟩ := Completed.unique child done run
  by_cases fits : size (actionStart p initial root) ≤ available p (actionStart p initial root)
  · obtain ⟨u, actualRun, path, final⟩ := schedule_accepted entry loan rfl state fits safe peers past ticks
    rw [(Completed.unique child done actualRun).1]
    exact ⟨path, final⟩
  · have short := Nat.lt_of_not_ge fits
    have canonicalRun := (rejected_run child short).1
    rw [(Completed.unique child done canonicalRun).1]
    obtain ⟨first, frame⟩ := prelude child
    have back := (return_path child (rejected_ready child frame short)).1
    have aligned := action_aligned child
    simp only [canonicalTrace, if_neg fits, Transcript.length, Transcript.body, Transcript.child,
      List.length_nil, Nat.add_zero] at safe aligned ticks ⊢
    obtain ⟨path, final⟩ := schedule_replay entry loan state (first.append back) safe aligned peers past ticks
    refine ⟨.rejected ?_ ?_, final⟩
    · rw [history_link]; exact path
    · rw [applyHistory_regs, history_link]; exact return_pc _ _ _

end Discv5.SendWhoareyou.RISCV64.NativeAction
