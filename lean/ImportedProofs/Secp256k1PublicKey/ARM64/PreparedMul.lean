import ImportedProofs.Secp256k1PublicKey.ARM64.MulGeometry

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (codeLoaded_iff)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned regionSlice
  regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Secp256k1PointAdd.ARM64 (Readable Writable)
open Secp256k1PointMul.ARM64 (ValueAt image_base image_bytes)
open Secp256k1PointDouble (prime)

open Secp256k1PointMul.ARM64 (codeRegion stack source scalar destination modulus b3 aligned_delta)


private theorem call_registers (s : State) :
    (execute mulBranch s).readReg64 .x0 = s.readReg64 .x0 ∧
    (execute mulBranch s).readReg64 .x1 = s.readReg64 .x1 ∧
    (execute mulBranch s).readReg64 .x2 = s.readReg64 .x2 := by
  simp [mulBranch, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem branch_live (s : State) : (execute mulBranch s).status = s.status := by
  rfl

attribute [local irreducible] runDecoded execute

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem PreparedEntry.mulResources {base : Addr} {s t : State} (entry : EntryMemory base s)
    (h : PreparedEntry base s) (d : Dispatched base s t) (valid : validScalar (scalarOf s)) :
    MulResources (mulBase base) (execute mulBranch (runDecoded prepareMul t)) := by
  have inputs := mul_input entry h.preparation h.generatorPool h.available d valid
  have grants := h.preparation.resources entry d valid
  obtain ⟨_, effect⟩ := grants.effects
  let site := runDecoded prepareMul t
  let child := execute mulBranch site
  have prepared := prepare_effect t grants.aligned inputs.prepare
  have gate : t.pc = base + 0x74#64 := by
    unfold scalarOf at valid
    rw [d.pc, if_pos valid]
  have pc : site.pc = base + BitVec.ofNat 64 mulCall := by
    rw [show site.pc = _ from prepared.pc, gate]
    simp [mulCall, BitVec.add_assoc]
  have branch := mul_branch base site pc
  have live : child.status = .Running := (branch_live site).trans (prepared.live.trans d.live)
  have sp : child.sp = s.sp - 384#64 := branch.2.2.2.trans (prepared.stack.trans d.stack)
  have aligned := stackRegion_aligned s.sp 384 entry.aligned (by decide) entry.available
  have childBase : 928 ≤ child.sp.toNat := by
    rw [sp, BitVec.toNat_sub]
    change 928 ≤ (2 ^ 64 - 384 + s.sp.toNat) % 2 ^ 64
    have cap := s.sp.isLt
    have available := h.available
    omega
  have src : source child = ⟨s.sp - 384#64 + 32#64, 96⟩ := by
    unfold source
    rw [(call_registers site).2.2, prepared.generator, d.stack]
  have key : scalar child = ⟨s.sp - 384#64, 32⟩ := by
    unfold scalar
    rw [(call_registers site).2.1, prepared.scalar, d.stack]
  have dst : destination child = ⟨s.sp - 384#64 + 128#64, 96⟩ := by
    unfold destination
    rw [(call_registers site).1, prepared.dst, d.stack]
  have stackEq : stack child = regionSlice (completeStack s) 0 928 := by
    unfold stack Secp256k1PointMul.ARM64.privateBytes
    rw [sp, childStackSlice s (by decide : 928 ≤ 928)]
  have full := stackRegion_valid s.sp 1312 h.available
  have memStack : ∀ p, (stack child).Contains p → (completeStack s).Contains p := by
    rw [stackEq]
    exact regionSlice_inside _ _ _ full (by change 928 ≤ 1312; decide)
  have memSrc : ∀ p, (source child).Contains p → (completeStack s).Contains p := by
    rw [src]
    exact localSlotContains h.available (offset := 32) (size := 96) (by decide)
  have memScalar : ∀ p, (scalar child).Contains p → (completeStack s).Contains p := by
    rw [key]
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using
      localSlotContains h.available (offset := 0) (size := 32) (by decide)
  have memDst : ∀ p, (destination child).Contains p → (completeStack s).Contains p := by
    rw [dst]
    exact localSlotContains h.available (offset := 128) (size := 96) (by decide)
  have codeText (i : Mul) : text (images base (.mul i)) = codeRegion (mulBase base) i := by
    unfold text
    change (⟨(Secp256k1PointMul.ARM64.images (mulBase base) i).base,
      (Secp256k1PointMul.ARM64.images (mulBase base) i).code.length⟩ : Region) = _
    rw [image_base, image_bytes]
  have read (p : Addr) (grant : s.mem.canRead p 1 = true) : child.mem.canRead p 1 = true := by
    rw [show child.mem = _ from branch.2.2.1]
    exact prepare_read d effect grant
  have write (p : Addr) (grant : s.mem.canWrite p 1 = true) : child.mem.canWrite p 1 = true := by
    rw [show child.mem = _ from branch.2.2.1, show site.mem.canWrite p 1 = _ from prepare_write d effect p]
    exact grant
  have poolKept (r : Region) (away : (completeStack s).Disjoint r) : KeepsRegion child.mem s.mem r := by
    rw [show child.mem = _ from branch.2.2.1]
    exact prepare_keeps_region entry d effect r (disjoint_subsets away h.localInside (fun _ hp => hp))
      (disjoint_subsets away h.spillInside (fun _ hp => hp))
  have modKept := poolKept _ h.mulPool.modulusAway
  have b3Kept := poolKept _ h.mulPool.b3Away
  have atBase : base.toNat % 4 = 0 := (codeLoaded_iff.mp (h.loadedImages .wrapper)).1
  have slotAligned {off : Addr} (fit : off.toNat % 8 = 0) : (child.sp + off).toNat % 8 = 0 := by
    have a : child.sp.toNat % 16 = 0 := by rw [sp]; exact aligned
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    omega
  refine {
    pc := branch.1
    live := live
    loaded := ?_
    codeValid := ?_
    stackAvailable := childBase
    stackAligned := ?_
    returnAligned := branch.2.1.symm ▸ aligned_delta atBase (by decide : (0xe0#64).toNat % 4 = 0)
    returnOutside := fun i => branch.2.1.symm ▸ return_outside_mul base i
    sourceValid := ?_
    scalarValid := ?_
    outputValid := ?_
    sourceAligned := ?_
    scalarAligned := ?_
    outputAligned := ?_
    modulusValid := h.mulPool.modulusValid
    b3Valid := h.mulPool.b3Valid
    modulusAligned := h.mulPool.modulusAligned
    b3Aligned := h.mulPool.b3Aligned
    stackSource := ?_
    stackScalar := ?_
    stackOutput := ?_
    stackCode := ?_
    stackModulus := disjoint_subsets h.mulPool.modulusAway memStack (fun _ hp => hp)
    stackB3 := disjoint_subsets h.mulPool.b3Away memStack (fun _ hp => hp)
    outputCode := ?_
    outputModulus := disjoint_subsets h.mulPool.modulusAway memDst (fun _ hp => hp)
    outputB3 := disjoint_subsets h.mulPool.b3Away memDst (fun _ hp => hp)
    sourceRead := fun p hp => read p (h.stackRead p (memSrc p hp))
    scalarRead := fun p hp => read p (h.stackRead p (memScalar p hp))
    stackRead := fun p hp => read p (h.stackRead p (memStack p hp))
    stackWrite := fun p hp => write p (h.stackWrite p (memStack p hp))
    outputWrite := fun p hp => write p (h.stackWrite p (memDst p hp))
    modulusRead := fun p hp => read p (h.mulPool.modulusRead p hp)
    b3Read := fun p hp => read p (h.mulPool.b3Read p hp)
    modulusValue := ?_
    inverseValue := ?_
    oneValue := ?_
    b3Value := ?_
    reduced := inputs.reduced
    point := ?_
  }
  · intro i
    rw [show child.mem = _ from branch.2.2.1]
    exact h.codeKept entry d effect (.mul i)
  · intro i
    rw [← codeText]
    exact (codeLoaded_iff.mp (h.loadedImages (.mul i))).2.1
  · change (child.sp &&& 15#64 == 0#64) = true
    rw [sp]
    exact beq_iff_eq.mpr (mask_aligned _ aligned)
  · rw [src, localSlice s (offset := 32) (size := 96) (by decide)]
    exact regionSlice_valid _ _ _ full (by change 1056 ≤ 1312; decide)
  · rw [key, show (⟨s.sp - 384#64, 32⟩ : Region) = ⟨s.sp - 384#64 + BitVec.ofNat 64 0, 32⟩ by simp]
    rw [localSlice s (offset := 0) (size := 32) (by decide)]
    exact regionSlice_valid _ _ _ full (by change 960 ≤ 1312; decide)
  · rw [dst, localSlice s (offset := 128) (size := 96) (by decide)]
    exact regionSlice_valid _ _ _ full (by change 1152 ≤ 1312; decide)
  · rw [src, ← sp]
    exact slotAligned (off := 32) (by decide)
  · rw [key, ← sp]
    have zero := slotAligned (off := 0) (by decide)
    change (child.sp + 0#64).toNat % 8 = 0 at zero
    rwa [BitVec.add_zero] at zero
  · rw [dst, ← sp]
    exact slotAligned (off := 128) (by decide)
  · rw [src, stack, sp]
    exact childLocalApart h.available (sub := 928) (offset := 32) (size := 96) (by decide) (by decide)
  · rw [key, stack, sp]
    simpa only [BitVec.add_zero] using childLocalApart h.available (sub := 928) (offset := 0) (size := 32)
      (by decide) (by decide)
  · rw [dst, stack, sp]
    exact childLocalApart h.available (sub := 928) (offset := 128) (size := 96) (by decide) (by decide)
  · intro i
    rw [← codeText]
    exact disjoint_subsets (h.textAway (.mul i)) memStack (fun _ hp => hp)
  · intro i
    rw [← codeText]
    exact disjoint_subsets (h.textAway (.mul i)) memDst (fun _ hp => hp)
  · have eq := modKept.limbs h.mulPool.modulusValid 0 (by change 32 ≤ 72; decide)
    simp only [BitVec.add_zero] at eq
    exact (congrArg Crypto.P256.ModAdd.Words.value eq).trans h.mulPool.modulusValue
  · exact (modKept.word h.mulPool.modulusValid 32 (by change 40 ≤ 72; decide)).trans h.mulPool.inverseValue
  · exact (congrArg Crypto.P256.ModAdd.Words.value (modKept.limbs h.mulPool.modulusValid 40 (by change 72 ≤ 72; decide))).trans
      h.mulPool.oneValue
  · have eq := b3Kept.limbs h.mulPool.b3Valid 0 (by change 32 ≤ 32; decide)
    simp only [BitVec.add_zero] at eq
    exact (congrArg Crypto.P256.ModAdd.Words.value eq).trans h.mulPool.b3Value

  · change Secp256k1PointDouble.Valid (Secp256k1PointAdd.ARM64.pointAt child.mem (source child).base)
    rw [inputs.rawPoint]
    exact generator_valid

end Discv5.Imported.Secp256k1PublicKey.ARM64
