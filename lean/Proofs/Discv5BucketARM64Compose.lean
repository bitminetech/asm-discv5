import Proofs.Discv5BucketARM64Replay
import Proofs.Discv5LogDistanceARM64

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline

theorem after_call {s c : State} {events : List Discv5.LogDistance.ARM64.Access}
    (proof : Discv5.LogDistance.ARM64.EqualStatement)
    (entry : Entry s) (run : Discv5.LogDistance.ARM64.Completed (entered s) c events) :
    AfterCall s c := by
  have ⟨returned, sp, live, frame⟩ := proof.abi _ _ _ (log_entry entry) run
  have memory := frame.memory
  refine ⟨returned, live, sp, memory, ?_⟩
  intro i low high
  let r := BitVec.ofNat 5 i
  have different (v : BitVec 5) (hv : v.toNat < 19 ∨ 28 < v.toNat) : r ≠ v := by
    intro equality
    have n := congrArg BitVec.toNat equality
    change i % 2 ^ 5 = v.toNat at n
    rw [Nat.mod_eq_of_lt (by omega)] at n
    omega
  have eq := frame.registers r (different 0 (Or.inl (by decide))) (different 2 (Or.inl (by decide)))
    (different 3 (Or.inl (by decide))) (different 4 (Or.inl (by decide))) (different 5 (Or.inl (by decide)))
  have old : (entered s).regs.read r = s.regs.read r := by
    have a := different 0#5 (Or.inl (by decide))
    have b := different 29#5 (Or.inr (by decide))
    have c := different 30#5 (Or.inr (by decide))
    simp only [entered, prepared, pushed, State.setPC, State.advancePC, State.setMem, State.writeReg64,
      RegFile.write, RegFile.read]
    simp [a, b, c]
  exact congrArg (fun value => if r == 31#5 then 0#64 else value) (eq.trans old)

theorem combine {s c : State} {log : List Discv5.LogDistance.ARM64.Access}
    (proof : Discv5.LogDistance.ARM64.EqualStatement) (entry : Entry s)
    (run : Discv5.LogDistance.ARM64.Completed (entered s) c log) :
    Completed s (finished s c) (callTrace s log) := by
  have post := after_call proof entry run
  have ⟨granted, _⟩ := proof.memorySafety _ _ _ (log_entry entry) run
  have away : ∀ event ∈ log, event.1 ≠ continuation s := by
    intro event seen forbidden
    have here := (granted event seen).1 0 (by decide)
    have inCode : (calleeCode s).Contains event.1 := by simpa using here
    exact entry.continuationSeparate.2 (forbidden ▸ inCode)
  have head : Replay s.pc (continuation s) s (headTrace s) (entered s) :=
    (setup entry).append (invoke entry)
  have callee := inline_log_replay (base := s.pc) run.1 away
  have tail : Replay s.pc (continuation s) c (tailTrace s) (finished s c) := by
    have stack := ((adjustments entry post).append (restore_five entry post)).append (restore_return entry post)
    exact stack
  exact ⟨(head.append callee).append tail, rfl⟩

theorem completed_witness {s : State} (proof : Discv5.LogDistance.ARM64.EqualStatement)
    (entry : Entry s) : ∃ c log, Discv5.LogDistance.ARM64.Completed (entered s) c log ∧
      log.length ≤ 40 ∧ Completed s (finished s c) (callTrace s log) := by
  obtain ⟨c, log, run, bound, _, _⟩ := proof.termination _ (log_entry entry)
  exact ⟨c, log, run, bound, combine proof entry run⟩

theorem finished_result {s c : State} {log : List Discv5.LogDistance.ARM64.Access}
    (proof : Discv5.LogDistance.ARM64.EqualStatement) (entry : Entry s)
    (run : Discv5.LogDistance.ARM64.Completed (entered s) c log) :
    (finished s c).readReg64 .x0 =
      BitVec.ofNat 64 (reference (recordedLocalId s) (recordedCandidateId s)) := by
  have result := proof.reference _ _ _ (log_entry entry) run
  obtain ⟨left, right⟩ := entered_ids entry
  change c.readReg64 .x0 =
    BitVec.ofNat 64 (Discv5.LogDistance.reference
      (Discv5.LogDistance.ARM64.readNodeId (entered s).mem (Discv5.LogDistance.ARM64.leftBuffer (entered s)).base)
      (Discv5.LogDistance.ARM64.readNodeId (entered s).mem (Discv5.LogDistance.ARM64.rightBuffer (entered s)).base)) at result
  rw [left, right] at result
  change BitVec.ofNat 64 ((c.readReg64 .x0).toNat - 240) = _
  rw [result, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · rfl
  · exact Nat.lt_of_le_of_lt (Discv5.LogDistance.reference_le_256 _ _) (by decide : 256 < 2 ^ 64)

end Discv5.Bucket.ARM64
