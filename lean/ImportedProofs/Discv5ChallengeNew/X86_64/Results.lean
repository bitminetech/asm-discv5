import Requirements.Discv5ChallengeNewX86_64
import ImportedProofs.Discv5ChallengeNew.X86_64.Packet
import ImportedProofs.Discv5ChallengeNew.X86_64.PublicTrace
import ImportedProofs.Discv5ChallengeNew.X86_64.SerialFlatten

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Reseed.X86_64 (read_word_congr)

theorem Completed.execution {s t : Cpu} {sha d a trace} (entry : Entry s sha d a)
    (done : Completed s sha d t trace) :
    ∃ run : Execution s sha d a t, NativeChain s sha d a s run.chunks t ∧
      run.chunks.flatMap Chunk.publicEvents = trace ∧ ABI s t ∧ Frame s t.mem := by
  obtain ⟨u, run, path, pc, stack, live, frame⟩ := execution_exists entry
  obtain ⟨events, result⟩ := (path.serial (tick := 0) entry).return_unique entry done.run pc done.returned
  subst u
  exact ⟨run, path, events, ⟨pc, stack, live, run.restore_regs entry, path.platform entry⟩, frame⟩

theorem ABI.with_memory {s t : Cpu} (abi : ABI s t) (other : Mem) :
    ABI s {t with mem := other} := abi

private theorem slot_protected {s : Cpu} {sha d a} (entry : Entry s sha d a) {i : Nat}
    (within : i < 136) : (scope s sha).protected (challenge s + BitVec.ofNat 64 i) := by
  apply Or.inr
  exact ⟨slotLoan s, by simp, caller_region_contains_offset _ entry.slotValid i within⟩

theorem functional_with_memory {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (valid : functional s t) {other : Mem}
    (same : KeepsBorrowed (scope s sha) t.mem.read other.read) : functional s {t with mem := other} := by
  obtain ⟨sender, endpoint, timestamp, frame, finalCounter⟩ := valid
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (same _ (slot_protected entry (i := i.val) (by omega))).trans (sender i)
  · intro i
    have agrees := same _ (slot_protected entry (i := 32+i.val) (by omega))
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at agrees
    exact agrees.trans (endpoint i)
  · refine (read_word_congr _ _ _ (fun i hi => ?_)).trans timestamp
    have agrees := same _ (slot_protected entry (i := 64+i) (by omega))
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at agrees
    exact agrees
  · intro i bound
    have len : (reference (input s)).clear.length = 63 := clearBytes_length _ _ _ _
    have inside : 72+i < 136 := by omega
    have agrees := same _ (slot_protected entry inside)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at agrees
    exact agrees.trans (frame i bound)
  · refine (read_word_congr _ _ _ (fun i hi => ?_)).trans finalCounter
    exact same _ (.inr ⟨counterBytes s, by simp, caller_region_contains_offset _ entry.counterValid i hi⟩)

set_option maxHeartbeats 1600000 in
theorem execution_disclosure {s t u v : Cpu} {sha d a b} (le : Entry s sha d a) (re : Entry t sha d b)
    (left : Execution s sha d a u) (right : Execution t sha d b v)
    (same : SameDisclosedFields (input s) (input t)) : Disclosed s t u v := by
  obtain ⟨senderL, endpointL, timeL, frameL, countL⟩ := left.functional le
  obtain ⟨senderR, endpointR, timeR, frameR, countR⟩ := right.functional re
  have agrees := reference_disclosure same
  have lenL : (reference (input s)).clear.length = 63 := clearBytes_length _ _ _ _
  have lenR : (reference (input t)).clear.length = 63 := clearBytes_length _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (senderL i).trans ((congrArg (fun output => output.sender i) agrees).trans (senderR i).symm)
  · intro i
    exact (endpointL i).trans ((congrArg (fun output => output.endpoint i) agrees).trans (endpointR i).symm)
  · exact timeL.trans ((congrArg Output.sent agrees).trans timeR.symm)
  · intro i hi
    have hl : i < (reference (input s)).clear.length := by rw [lenL]; exact hi
    have hr : i < (reference (input t)).clear.length := by rw [lenR]; exact hi
    have bytes : (reference (input s)).clear = (reference (input t)).clear := congrArg Output.clear agrees
    rw [frameL i hl, frameR i hr, bytes]
  · exact countL.trans ((congrArg Output.randomCounter agrees).trans countR.symm)

end Discv5.ChallengeNew.X86_64
