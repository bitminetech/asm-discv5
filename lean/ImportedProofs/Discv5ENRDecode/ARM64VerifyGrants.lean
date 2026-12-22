import ImportedProofs.Discv5ENRDecode.ARM64VerifyInputs

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.Secp256k1.Verify.ARM64
  renaming privateStack → verifyStack, resultBuffer → verifyOutput, keyBuffer → verifyInput,
    messageBuffer → verifyHash, signatureBuffer → verifySignatureRegion

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private theorem swapRegions {a b : Region} (apart : a.Disjoint b) : b.Disjoint a :=
  fun p h => apart p ⟨h.2, h.1⟩

theorem VerifyInputs.grants {base target copy sha keccak calls encoded scratch out stack s initial}
    (values : VerifyInputs base target copy sha keccak calls encoded scratch out stack s)
    (align : scratch.base.toNat % 8 = 0)
    (image : VerifyImageMap (target .verify) (base + 0x47c) s)
    (stackCode : stack.Disjoint (verifyImageRegion (target .verify)))
    (scratchCode : scratch.Disjoint (verifyImageRegion (target .verify)))
    (frame : SavedReturnFrame initial s) : VerifyCallGrants base target initial s := by
  let e := verifyEntry base target s
  have mem := values.memory
  have capacity := mem.capacity
  have size := mem.size
  have key : verifyInput e = regionSlice out 32 33 := by
    change (⟨s.readReg64 .x21 + 32#64, 33⟩ : Region) = _
    rw [mem.outPtr]
    rfl
  have hash : verifyHash e = regionSlice scratch 440 32 := by
    change (⟨s.readReg64 .x20 + 440#64, 32⟩ : Region) = _
    rw [mem.scratchPtr]
    rfl
  have sig : verifySignatureRegion e = regionSlice scratch 8 64 := by
    change (⟨s.readReg64 .x20 + 8#64, 64⟩ : Region) = _
    rw [mem.scratchPtr]
    rfl
  have verdict : verifyOutput e = regionSlice scratch 472 8 := by
    change (⟨s.readReg64 .x20 + 472#64, 8⟩ : Region) = _
    rw [mem.scratchPtr]
    rfl
  have below : verifyStack e = regionSlice stack 0 1856 :=
    callerStack_slice (sp := s.sp) (width := 1856) mem.stackPtr (by decide)
  have imageRegion : Discv5.IDVerify.Supplier.ARM64.region e.pc = verifyImageRegion (target .verify) := rfl
  have fit : 0 + 1856 ≤ stack.bytes := by rw [mem.layout.stackWidth]; decide
  have stackIn := regionSlice_inside stack 0 1856 mem.layout.stackValid fit
  have keyIn := regionSlice_inside out 32 33 mem.outMap.valid (by omega)
  have hashIn := regionSlice_inside scratch 440 32 mem.layout.scratchValid (by omega)
  have sigIn := regionSlice_inside scratch 8 64 mem.layout.scratchValid (by omega)
  have verdictIn := regionSlice_inside scratch 472 8 mem.layout.scratchValid (by omega)
  have link : e.readReg64 .lr = base + 0x47c := by simp [e, verifyEntry, Reg.lr]
  have keyAlign : (e.readReg64 .x0).toNat % 8 = 0 := by
    change (s.readReg64 .x21 + 32#64).toNat % 8 = 0
    rw [mem.outPtr]
    have a := mem.address
    bv_omega
  have outputAlign : (e.readReg64 .x3).toNat % 8 = 0 := by
    change (s.readReg64 .x20 + 472#64).toNat % 8 = 0
    rw [mem.scratchPtr]
    bv_omega
  have mapped : Check.Loan e := by
    refine ⟨values.live, callerStack_room mem.layout.stackValid
      mem.layout.stackWidth mem.stackPtr, mem.aligned, keyAlign, outputAlign,
      below.symm ▸ mem.stackMap.slice fit, key.symm ▸ values.key, hash.symm ▸ values.digest,
      sig.symm ▸ values.signature, verdict.symm ▸ mem.scratchMap.slice (by omega),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [link]; exact image⟩
    · rw [below, key]; exact swapRegions (disjoint_subsets mem.layout.outputStack keyIn stackIn)
    · rw [below, hash]; exact swapRegions (disjoint_subsets mem.layout.scratchStack hashIn stackIn)
    · rw [below, sig]; exact swapRegions (disjoint_subsets mem.layout.scratchStack sigIn stackIn)
    · rw [below, verdict]; exact swapRegions (disjoint_subsets mem.layout.scratchStack verdictIn stackIn)
    · rw [below, imageRegion]
      exact fun a h => stackCode a ⟨stackIn a h.1, h.2⟩
    · rw [verdict, key]; exact disjoint_subsets mem.layout.scratchOutput verdictIn keyIn
    · rw [verdict, hash]
      exact swapRegions (regionSlices_disjoint scratch 440 32 472 8 mem.layout.scratchValid (by decide) (by omega))
    · rw [verdict, sig]
      exact swapRegions (regionSlices_disjoint scratch 8 64 472 8 mem.layout.scratchValid (by decide) (by omega))
    · rw [verdict, imageRegion]
      exact fun a h => scratchCode a ⟨verdictIn a h.1, h.2⟩
  refine ⟨mem.caller, image.continuation, ?_, mapped, frame, ?_, ?_⟩
  · apply (allPerm_true_iff _ _ _ _).mpr
    intro i hi
    apply mem.scratchMap.read
    rw [mem.scratchPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ mem.layout.scratchValid _ (by omega)
  · intro i hi hit
    have inside := regionWithin hit
    change Discv5.Zero.ARM64.Within (s.sp - 1856#64) 1856 (s.sp + BitVec.ofNat 64 i) at inside
    apply differentSlices (base := s.sp - 1856#64) (a := 0) (b := 1856) (n := 1856) (m := 96)
      (p := s.sp + BitVec.ofNat 64 i) (by decide) (by decide)
      (by simpa only [BitVec.add_zero] using inside)
    exact ⟨i, hi, by rw [BitVec.sub_add_cancel]⟩
  · intro i hi hit
    change (verifyOutput e).Contains _ at hit
    rw [verdict] at hit
    apply mem.layout.scratchStack _ ⟨verdictIn _ hit, ?_⟩
    rw [mem.stackPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ mem.layout.stackValid _ (by rw [mem.layout.stackWidth]; omega)

end Discv5.ENRDecode.ARM64
