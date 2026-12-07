import Proofs.Discv5LookupDistancesARM64Frame
import Proofs.Discv5BucketARM64Replay
import Requirements.Discv5LookupDistancesARM64

namespace Discv5.LookupDistances.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length read64_same inline_log_replay)
open Discv5.Copy.ARM64 (writeBytes_readable)

theorem entered_mem (s : State) : (entered s).mem = s.mem.writeBytes (stack s).base (savedBytes s 6) := by
  simp only [entered, State.setPC, State.writeReg64, pushed_mem]

private theorem entered_readable {s : State} (entry : Entry s) {r : Region} (valid : r.Valid)
    (separate : ∀ p, (stack s).Contains p → ¬r.Contains p)
    (readable : ∀ i < 4, s.mem.canRead (r.base + BitVec.ofNat 64 (8 * i)) 8 = true)
    (i : Nat) (within : i < 4) (extent : r.size = 32) :
    (entered s).mem.canRead (r.base + BitVec.ofNat 64 (8 * i)) 8 = true := by
  rw [entered_mem, writeBytes_readable]
  · exact readable i within
  · intro address read spilled
    obtain ⟨j, bound, readAt⟩ := read
    obtain ⟨k, saved, spillAt⟩ := spilled
    have inStack : (stack s).Contains address := spillAt.symm ▸ offset_in (stack_valid entry) (by
      rw [saved_length] at saved
      exact saved)
    apply separate address inStack
    rw [readAt, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in valid (by omega)

theorem callee_entry {s : State} (entry : Entry s) : Discv5.LogDistance.ARM64.Entry (entered s) := by
  have size : (savedBytes s 6).length ≤ 96 := by rw [saved_length]; decide
  have resumeHere : (resume s.pc).toNat % 4 = 0 ∧ (entered s).mem.canExec (resume s.pc) 4 = true := by
    rw [entered_mem]
    have loaded := caller_image_spill (s := s) entry (bytes := savedBytes s 6) size ⟨8, by decide⟩
    exact ⟨loaded.1, loaded.2.1⟩
  have outside : ¬(calleeCode s).Contains (resume s.pc) := by
    intro member
    exact entry.separateCode _ member (offset_in entry.callerCodeValid (i := 32) (by change 32 < 160; decide))
  have mapped : Discv5.LogDistance.ARM64.ImageLoaded (entered s).pc (entered s).mem := by
    rw [entered_mem]
    exact callee_image_spill (s := s) entry (bytes := savedBytes s 6) size
  refine ⟨entry.running, mapped, entry.calleeCodeValid, entry.targetIdValid,
    entry.remoteIdValid, ?_, ?_, stack_aligned entry, outside, resumeHere.1, resumeHere.2⟩
  · exact fun i hi => entered_readable entry entry.targetIdValid (fun p hit => (entry.stackSeparate p hit).2.2.1)
      entry.targetIdRead i hi rfl
  · exact fun i hi => entered_readable entry entry.remoteIdValid (fun p hit => (entry.stackSeparate p hit).2.2.2)
      entry.remoteIdRead i hi rfl

private theorem entered_word {s : State} (entry : Entry s) {r : Region} (valid : r.Valid)
    (separate : ∀ p, (stack s).Contains p → ¬r.Contains p) (extent : r.size = 32) (i : Nat) (within : i < 4) :
    Discv5.LogDistance.ARM64.idWord (entered s).mem r.base i = Discv5.LogDistance.ARM64.idWord s.mem r.base i := by
  unfold Discv5.LogDistance.ARM64.idWord
  apply congrArg rev64
  apply read64_same
  intro j hj
  rw [entered_mem]
  apply spill_outside entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  intro hit
  apply separate _ hit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in valid (by omega)

theorem target_word {s : State} (entry : Entry s) (i : Nat) (within : i < 4) :
    Discv5.LogDistance.ARM64.idWord (entered s).mem (targetId s).base i =
      Discv5.LogDistance.ARM64.idWord s.mem (targetId s).base i :=
  entered_word entry entry.targetIdValid (fun p hit => (entry.stackSeparate p hit).2.2.1) rfl i within

theorem remote_word {s : State} (entry : Entry s) (i : Nat) (within : i < 4) :
    Discv5.LogDistance.ARM64.idWord (entered s).mem (remoteId s).base i =
      Discv5.LogDistance.ARM64.idWord s.mem (remoteId s).base i :=
  entered_word entry entry.remoteIdValid (fun p hit => (entry.stackSeparate p hit).2.2.2) rfl i within

theorem entered_ids {s : State} (entry : Entry s) :
    Discv5.LogDistance.ARM64.readNodeId (entered s).mem
      (Discv5.LogDistance.ARM64.leftBuffer (entered s)).base = targetValue s ∧
    Discv5.LogDistance.ARM64.readNodeId (entered s).mem
      (Discv5.LogDistance.ARM64.rightBuffer (entered s)).base = remoteValue s := by
  change Discv5.LogDistance.ARM64.readNodeId (entered s).mem (targetId s).base =
      Discv5.LogDistance.ARM64.readNodeId s.mem (targetId s).base ∧
    Discv5.LogDistance.ARM64.readNodeId (entered s).mem (remoteId s).base =
      Discv5.LogDistance.ARM64.readNodeId s.mem (remoteId s).base
  constructor <;> unfold Discv5.LogDistance.ARM64.readNodeId
  · rw [target_word entry 0 (by decide), target_word entry 1 (by decide),
      target_word entry 2 (by decide), target_word entry 3 (by decide)]
  · rw [remote_word entry 0 (by decide), remote_word entry 1 (by decide),
      remote_word entry 2 (by decide), remote_word entry 3 (by decide)]

theorem callee_replay (callee : Discv5.LogDistance.ARM64.EqualStatement)
    {s t : State} {trace : List Discv5.LogDistance.ARM64.Access} (entry : Entry s)
    (checked : Discv5.LogDistance.ARM64.Completed (entered s) t trace) :
    Replay s.pc (continuation s) (entered s) (trace.map logAccess) t := by
  apply inline_log_replay checked.1
  intro event inTrace equal
  have grant := (callee.memorySafety _ _ _ (callee_entry entry) checked).1 event inTrace
  apply entry.continuationSeparate.2
  rw [← equal]
  simpa using grant.1 0 (by decide)

end Discv5.LookupDistances.ARM64
