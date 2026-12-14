import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationMapping

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets stackRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1Decompress.ARM64 (Entry images linked LiftImage)
open Discv5.Imported.Secp256k1Decompress.ARM64
  renaming stack → decompressStack, input → decompressInput, output → decompressOutput
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure DecompressLiterals (base : BitVec 64) (m : Memory) : Prop where
  modulus : (readLimbs m (base + 0xf28#64)).value = prime
  inverse : m.read64 (base + 0xf48#64) = 0xd838091dd2253531#64
  one : (readLimbs m (base + 0xf50#64)).value = encodeMont prime 1
  r2 : (readLimbs m (base + 0xf70#64)).value = 0x1000007a2000e90a1
  seven : (readLimbs m (base + 0x1058#64)).value = 0x700001ab7
  exponent : (readLimbs m (base + 0x1098#64)).value = sqrtExponent

theorem DecompressLiterals.staged {base : BitVec 64} {m : Memory} {paint : BitVec 64 → Bool}
    (literals : DecompressLiterals base m) : DecompressLiterals base (eagerOn paint m) := by
  have word (a : BitVec 64) : (eagerOn paint m).read64 a = m.read64 a := by
    simp [Memory.read64]
  have limbs (a : BitVec 64) : readLimbs (eagerOn paint m) a = readLimbs m a := by
    simp [readLimbs, word]
  exact ⟨by rw [limbs]; exact literals.modulus, by rw [word]; exact literals.inverse,
    by rw [limbs]; exact literals.one, by rw [limbs]; exact literals.r2,
    by rw [limbs]; exact literals.seven, by rw [limbs]; exact literals.exponent⟩

/-- Construct the supplier entry by lending its exact stack and output slices.
Only the transient supplier copy marks these writable bytes eager. -/
theorem decompressGrants_ofMap {call : State}
    (live : call.status = .Running)
    (aligned : call.sp.toNat % 16 = 0)
    (room : 704 ≤ call.sp.toNat)
    (baseAligned : call.pc.toNat % 8 = 0)
    (stackMap : MutableMapping call.mem (decompressStack call))
    (pointMap : MutableMapping call.mem (decompressOutput call))
    (keyMap : Readable call.mem (decompressInput call))
    (imageMap : Readable call.mem (linked call))
    (stackInput : (decompressStack call).Disjoint (decompressInput call))
    (stackOutput : (decompressStack call).Disjoint (decompressOutput call))
    (stackCode : (decompressStack call).Disjoint (linked call))
    (outputInput : (decompressOutput call).Disjoint (decompressInput call))
    (outputCode : (decompressOutput call).Disjoint (linked call))
    (code : ∀ routine, (images call.pc routine).CodeLoaded call.mem)
    (withinImage : ∀ routine i, i < (images call.pc routine).code.length →
      (linked call).Contains ((images call.pc routine).base + BitVec.ofNat 64 i))
    (literals : DecompressLiterals (LiftImage call).base call.mem)
    (inverseExponent : (readLimbs call.mem (call.pc + 0x1b48#64)).value =
      Discv5.Imported.Secp256k1PointAffine.inverseExponent)
    (continuation : ∀ routine, (images call.pc routine).fetch (call.readReg64 .lr) = none) :
    DecompressCallGrants call := by
  let paint := markMutable (decompressStack call) (decompressOutput call)
  have clear {a : BitVec 64} (stack : ¬ (decompressStack call).Contains a)
      (point : ¬ (decompressOutput call).Contains a) : paint a = false := markMutable_clear stack point
  have clearImage {a : BitVec 64} (h : (linked call).Contains a) : paint a = false :=
    clear (fun x => stackCode a ⟨x, h⟩) (fun x => outputCode a ⟨x, h⟩)
  have checked := literals.staged (paint := paint)
  exact ⟨inverseExponent, continuation, paint, fun _ => False, fun _ h => h.elim,
    fun _ hs hp => clear hs hp,
    ⟨live, fun r => codeLoaded_staged (code r) (fun i hi => clearImage (withinImage r i hi)),
      room, aligned, baseAligned,
      stackMap.staged (fun _ h => markMutable_true.mpr (.inl h)),
      Readable.staged keyMap (fun a h => clear (fun x => stackInput a ⟨x, h⟩) (fun x => outputInput a ⟨x, h⟩)),
      pointMap.staged (fun _ h => markMutable_true.mpr (.inr h)),
      Readable.staged imageMap (fun _ h => clearImage h), stackInput, stackOutput, stackCode,
      outputInput, outputCode, checked.modulus, checked.inverse, checked.one,
      checked.r2, checked.seven, checked.exponent⟩⟩


def decompressImageRegion (base : BitVec 64) : Region := ⟨base, 0x1b88⟩

structure DecompressImageMap (base returnPC : BitVec 64) (m : Memory) : Prop where
  alignment : base.toNat % 8 = 0
  reading : Readable m (decompressImageRegion base)
  code : ∀ routine, (images base routine).CodeLoaded m
  within : ∀ routine i, i < (images base routine).code.length →
    (decompressImageRegion base).Contains ((images base routine).base + BitVec.ofNat 64 i)
  literals : DecompressLiterals (base + 0xad0#64) m
  inverseExponent : (readLimbs m (base + 0x1b48#64)).value =
    Discv5.Imported.Secp256k1PointAffine.inverseExponent
  continuation : ∀ routine, (images base routine).fetch returnPC = none

theorem decompressGrants_atAuthentication {base target encoded scratch table out stack off wire rows r s n sp}
    (layout : CallerLayout encoded scratch out stack)
    (auth : PairAuthentication base target encoded table out sp off wire rows r s n)
    (loan : PairLoan base target encoded table out sp)
    (scratchPtr : s.readReg64 .x20 = scratch.base)
    (stackPtr : s.sp = stack.base + 1856#64)
    (aligned : s.sp.toNat % 16 = 0)
    (scratchCapacity : 10240 ≤ scratch.bytes)
    (stackMap : MutableMapping s.mem stack)
    (scratchMap : MutableMapping s.mem scratch)
    (imageMap : DecompressImageMap (target .decompress) (base + 0x3e0) s.mem)
    (stackCode : stack.Disjoint (decompressImageRegion (target .decompress)))
    (scratchCode : scratch.Disjoint (decompressImageRegion (target .decompress)))
    (outCode : out.Disjoint (decompressImageRegion (target .decompress))) :
    DecompressCallGrants (decompressEntry base target (requiredKeysGate base s)) := by
  let call := decompressEntry base target (requiredKeysGate base s)
  have callPC : call.pc = target .decompress := rfl
  have callSP : call.sp = s.sp := rfl
  have callInput : decompressInput call = regionSlice out 32 33 := by
    change (⟨s.readReg64 .x21 + 32#64, 33⟩ : Region) = _
    rw [auth.outReg]
    rfl
  have callPoint : decompressOutput call = regionSlice scratch 376 64 := by
    change (⟨s.readReg64 .x20 + 376#64, 64⟩ : Region) = _
    rw [scratchPtr]
    rfl
  have callStack : decompressStack call = regionSlice stack 1152 704 :=
    callerStack_slice (callSP.trans stackPtr) (by decide)
  have same (a : BitVec 64) (h : ¬ out.Contains a) : call.mem.cells a = s.mem.cells a := by
    change (s.mem.write64 (s.readReg64 .x21 + 128#64) (s.readReg64 .x27)).cells a = _
    rw [auth.outReg]
    apply writeWord_outside
    intro i hi eq
    apply h
    apply sliceInRegion loan.outValid (off := 128) (n := 8) (by have := loan.outFit; omega)
    exact ⟨i, hi, eq⟩
  have sameImage (a : BitVec 64) (h : (decompressImageRegion (target .decompress)).Contains a) :
      call.mem.cells a = s.mem.cells a :=
    same a (fun x => outCode a ⟨x, h⟩)
  have samePerm (a : BitVec 64) : call.mem.perm a = s.mem.perm a := by
    change (s.mem.write64 (s.readReg64 .x21 + 128#64) (s.readReg64 .x27)).perm a = _
    rw [Discv5.Bucket.ARM64.write64_bytes]
    exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _
  have imageAddress : linked call = decompressImageRegion (target .decompress) := rfl
  have imageGrant : Readable call.mem (linked call) := by
    rw [imageAddress]
    refine ⟨imageMap.reading.valid, fun a h => ?_⟩
    rw [Discv5.ENREndpoint.ARM64.canRead_same _ _ (fun i hi => by
      have : i = 0 := by omega
      subst i
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using sameImage a h)]
    exact imageMap.reading.bytes a h
  have insideStack := regionSlice_inside stack 1152 704 layout.stackValid (by rw [layout.stackWidth]; decide)
  have insideOut := regionSlice_inside out 32 33 loan.outValid (by have := loan.outFit; omega)
  have insideScratch := regionSlice_inside scratch 376 64 layout.scratchValid (by omega)
  have capStack : 1152 + 704 ≤ stack.bytes := by rw [layout.stackWidth]; decide
  have capPoint : 376 + 64 ≤ scratch.bytes := by omega
  have keyReadable : Readable call.mem (decompressInput call) := by
    rw [callInput]
    refine ⟨regionSlice_valid out 32 33 loan.outValid (by have := loan.outFit; omega), fun a h => ?_⟩
    change (s.mem.write64 (s.readReg64 .x21 + 128#64) (s.readReg64 .x27)).canRead a 1 = true
    exact Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ (auth.memory.outputRead a (insideOut a h))
  have code : ∀ routine, (images call.pc routine).CodeLoaded call.mem := by
    intro routine
    obtain ⟨align, valid, checked⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp (imageMap.code routine)
    refine Crypto.ARM64.Imported.codeLoaded_iff.mpr ⟨align, valid, fun i hi => ?_⟩
    have hi' : i < (images (target .decompress) routine).code.length := callPC ▸ hi
    have keep := sameImage _ (imageMap.within routine i hi')
    simpa only [callPC, Memory.read8, Memory.perm, Memory.isLazyFree, keep] using checked i hi'
  have word (offset : Nat) (fits : offset + 8 ≤ 0x1b88) :
      call.mem.read64 (call.pc + BitVec.ofNat 64 offset) =
        s.mem.read64 (call.pc + BitVec.ofNat 64 offset) := by
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro i hi
    apply sameImage
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ imageMap.reading.valid _ (by
      change offset + i < 0x1b88
      omega)
  have limbs (offset : Nat) (fits : offset + 32 ≤ 0x1b88) :
      readLimbs call.mem (call.pc + BitVec.ofNat 64 offset) =
        readLimbs s.mem (call.pc + BitVec.ofNat 64 offset) := by
    unfold readLimbs
    have w0 := word offset (by omega)
    have w8 := word (offset + 8) (by omega)
    have w16 := word (offset + 16) (by omega)
    have w24 := word (offset + 24) (by omega)
    simp only [BitVec.ofNat_add] at w8 w16 w24
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, w0, w8, w16, w24]
  have atLift (offset : Nat) :
      (LiftImage call).base + BitVec.ofNat 64 offset = call.pc + BitVec.ofNat 64 (0xad0 + offset) := by
    change (call.pc + 0xad0#64) + _ = _
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have literals : DecompressLiterals (LiftImage call).base call.mem := by
    constructor
    · rw [atLift 0xf28, limbs (0xad0 + 0xf28) (by decide)]
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc, callPC] using imageMap.literals.modulus
    · rw [atLift 0xf48, word (0xad0 + 0xf48) (by decide)]
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc, callPC] using imageMap.literals.inverse
    · rw [atLift 0xf50, limbs (0xad0 + 0xf50) (by decide)]
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc, callPC] using imageMap.literals.one
    · rw [atLift 0xf70, limbs (0xad0 + 0xf70) (by decide)]
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc, callPC] using imageMap.literals.r2
    · rw [atLift 0x1058, limbs (0xad0 + 0x1058) (by decide)]
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc, callPC] using imageMap.literals.seven
    · rw [atLift 0x1098, limbs (0xad0 + 0x1098) (by decide)]
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc, callPC] using imageMap.literals.exponent
  refine decompressGrants_ofMap auth.running (callSP.symm ▸ aligned)
    (callSP.symm ▸ Nat.le_trans (by decide) (callerStack_room layout.stackValid layout.stackWidth stackPtr))
    imageMap.alignment
    (callStack.symm ▸ (stackMap.ofPerm samePerm).slice capStack)
    (callPoint.symm ▸ (scratchMap.ofPerm samePerm).slice capPoint) keyReadable imageGrant
    ?_ ?_ ?_ ?_ ?_ code imageMap.within literals
    (by rw [limbs 0x1b48 (by decide), callPC]; exact imageMap.inverseExponent) imageMap.continuation
  · rw [callStack, callInput]
    exact disjoint_subsets (fun a h => layout.outputStack a ⟨h.2, h.1⟩) insideStack insideOut
  · rw [callStack, callPoint]
    exact disjoint_subsets (fun a h => layout.scratchStack a ⟨h.2, h.1⟩) insideStack insideScratch
  · rw [callStack, imageAddress]
    exact disjoint_subsets stackCode insideStack (fun _ h => h)
  · rw [callPoint, callInput]
    exact disjoint_subsets layout.scratchOutput insideScratch insideOut
  · rw [callPoint, imageAddress]
    exact disjoint_subsets scratchCode insideScratch (fun _ h => h)

end Discv5.ENRDecode.ARM64
