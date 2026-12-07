import Proofs.Discv5ReqidOutARM64Step
import Proofs.Discv5CopyARM64Memory

namespace Discv5.ReqidOut.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read32_agrees savedBytes saved_length)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm readBytes_outside)
open Discv5.ENREndpoint.ARM64 (canRead_same read64_same)

theorem source_nat {s : State} (entry : Entry s) : (source s).toNat = (scratch s).toNat + 0x40 := by
  have cap := entry.scratchValid
  unfold destinationOffset at cap
  unfold source sourceOffset
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x40 < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem destination_nat {s : State} (entry : Entry s) :
    (destination s).toNat = (scratch s).toNat + 0x2b08 := by
  have cap := entry.scratchValid
  unfold destinationOffset at cap
  unfold destination destinationOffset
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x2b08 < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem length_nat {s : State} (entry : Entry s) :
    (lengthAddress s).toNat = (scratch s).toNat + 0x48 := by
  have cap := entry.scratchValid
  unfold destinationOffset at cap
  unfold lengthAddress lengthOffset
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x48 < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem input_valid {s : State} (entry : Entry s) : (input s).Valid := by
  change (source s).toNat + (length s).toNat ≤ 2^64
  rw [source_nat entry]
  have cap := entry.scratchValid
  have bound := entry.lengthBound
  unfold destinationOffset at *
  simp only [requestIdCapacity_eq] at *
  omega

theorem length_valid {s : State} (entry : Entry s) : (lengthLoan s).Valid := by
  change (lengthAddress s).toNat + 8 ≤ 2^64
  rw [length_nat entry]
  have cap := entry.scratchValid
  unfold destinationOffset at cap
  omega

theorem output_nowrap {s : State} (entry : Entry s) :
    (output s).base.toNat + (output s).size < 2^64 := by
  change (destination s).toNat + (encoded s).length < 2^64
  rw [destination_nat entry]
  exact entry.scratchValid

theorem input_output {s : State} (entry : Entry s) : (input s).Disjoint (output s) := by
  intro a read write
  have r : a.toNat < (source s).toNat + (length s).toNat := read.2
  have w : (destination s).toNat ≤ a.toNat := write.1
  rw [source_nat entry] at r
  rw [destination_nat entry] at w
  have n := entry.lengthBound
  rw [requestIdCapacity_eq] at n
  omega

theorem length_spill {s : State} (entry : Entry s) :
    (spilled s).canRead (lengthAddress s) 8 = true ∧ (spilled s).read64 (lengthAddress s) = length s := by
  have same (i : Nat) (hi : i < 8) :
      (spilled s).cells (lengthAddress s + BitVec.ofNat 64 i) =
      s.mem.cells (lengthAddress s + BitVec.ofNat 64 i) :=
    stack_prefix_outside entry (by rw [saved_length]; decide)
      (entry.separateStack _ (by simp) _ (offset_in (length_valid entry) hi))
  exact ⟨(canRead_same _ _ same).trans entry.lengthRead, read64_same _ same⟩

theorem identifier_spill {s : State} (entry : Entry s) :
    RLPBytes.ARM64.readBytes (spilled s) (source s) (length s).toNat = identifier s := by
  unfold spilled identifier
  apply readBytes_outside
  rintro a ⟨i, hi, rfl⟩ ⟨j, hj, eq⟩
  have hitInput : (input s).Contains (source s + BitVec.ofNat 64 i) :=
    offset_in (input_valid entry) hi
  have fit : j < 96 := by rw [saved_length] at hj; exact hj
  have hitStack : (stack s).Contains ((stack s).base + BitVec.ofNat 64 j) :=
    offset_in (stack_valid entry) fit
  exact entry.separateStack (input s) (by simp) _ hitInput (eq ▸ hitStack)

theorem target_nat {s : State} (entry : Entry s) :
    (target s.pc).toNat = s.pc.toNat - 0x3310 :=
  BitVec.toNat_sub_of_le entry.calleeBelow

theorem callee_valid {s : State} (entry : Entry s) : (calleeCode s).Valid := by
  change (target s.pc).toNat + 128 ≤ 2^64
  rw [target_nat entry]
  have low := entry.calleeBelow
  have high := s.pc.isLt
  omega

theorem callee_image_after_spill {s : State} (entry : Entry s) :
    RLPBytes.ARM64.ImageLoaded (target s.pc) (spilled s) := by
  intro i
  obtain ⟨align, grant, word⟩ := entry.calleeImage i
  refine ⟨align, ?_, ?_⟩
  · unfold spilled Memory.canExec
    rwa [writeBytes_allPerm]
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) word
    intro j hj
    apply stack_prefix_outside entry (by rw [saved_length]; decide)
    have fits : 4 * i.val + j < (calleeCode s).size := by
      change 4 * i.val + j < 128
      have bound := i.isLt
      omega
    have inside := offset_in (callee_valid entry) fits
    change (calleeCode s).Contains (target s.pc + BitVec.ofNat 64 (4 * i.val + j)) at inside
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inside
    exact entry.separateStack (calleeCode s) (by simp) _ inside

def outputMemory (s : State) : Memory := (spilled s).writeBytes (destination s) (encoded s)

theorem output_outside {s : State} (entry : Entry s) {a : Address} (outside : ¬(output s).Contains a) :
    (outputMemory s).cells a = (spilled s).cells a := by
  apply writeBytes_outside
  rintro ⟨j, hj, rfl⟩
  exact outside (offset_in (Nat.le_of_lt (output_nowrap entry)) hj)

theorem caller_image_after_output {s : State} (entry : Entry s) :
    ImageLoaded s.pc (outputMemory s) := by
  intro i
  obtain ⟨align, grant, word⟩ :=
    caller_image_after_pushes entry (bytes := savedBytes s 6) (by rw [saved_length]; decide) i
  refine ⟨align, ?_, ?_⟩
  · unfold outputMemory Memory.canExec
    rwa [writeBytes_allPerm]
  · apply Eq.trans (read32_agrees (before := spilled s) ?_) word
    intro j hj
    apply output_outside entry
    have fits : 4 * i.val + j < (callerCode s).size := by
      change 4 * i.val + j < 80
      have bound := i.isLt
      omega
    have inside := offset_in entry.callerValid fits
    change (callerCode s).Contains (s.pc + BitVec.ofNat 64 (4 * i.val + j)) at inside
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inside
    exact entry.outputCode (callerCode s) (by simp) _ inside

theorem stack_output_word {s : State} (entry : Entry s) {k : Nat} (fits : k < 12) :
    let a := Discv5.Bucket.ARM64.slot (stack s).base k
    (outputMemory s).canRead a 8 = true ∧ (outputMemory s).read64 a = (spilled s).read64 a := by
  let a := Discv5.Bucket.ARM64.slot (stack s).base k
  have same (i : Nat) (hi : i < 8) :
      (outputMemory s).cells (a + BitVec.ofNat 64 i) = (spilled s).cells (a + BitVec.ofNat 64 i) := by
    apply output_outside entry
    intro hit
    apply entry.separateStack (output s) (by simp) _ hit
    unfold a Discv5.Bucket.ARM64.slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (stack_valid entry) (by change 8 * k + i < 96; omega)
  exact ⟨(canRead_same _ _ same).trans (saved_readable entry 6 fits), read64_same _ same⟩

end Discv5.ReqidOut.ARM64
