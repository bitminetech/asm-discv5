import ImportedProofs.Secp256k1PublicKey.ARM64.AffineResources
import ImportedProofs.Secp256k1PublicKey.ARM64.FinishEntry

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_valid stackRegion_aligned disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Secp256k1PointMul.ARM64 (scopeAt stack destination)
open Secp256k1PointAffine.ARM64 (callOutput callStack)

def publicOutput (s : State) : Region := ⟨s.readReg64 .x1, 33⟩

structure OutputResources (base : Addr) (s : State) : Prop where
  valid : (publicOutput s).Valid
  write : Secp256k1PointAdd.ARM64.Writable (publicOutput s) s.mem
  stackAway : (completeStack s).Disjoint (publicOutput s)
  codeAway : (publicOutput s).Disjoint (text (program base))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem PreparedEntry.finishResources {base : Addr} {s decision t : State} (entry : EntryMemory base s)
    (h : PreparedEntry base s) (output : OutputResources base s)
    (d : Dispatched base s decision) (valid : validScalar (scalarOf s))
    {events : List InstructionObservation} (child : ChildTrace base (runDecoded prepareMul decision) events t)
    (result : ChildResult base (runDecoded prepareMul decision) t (scalarOf s))
    (outRegister : (runDecoded prepareMul decision).readReg64 .x20 = s.readReg64 .x1) :
    FinishResources base s t := by
  let site := runDecoded prepareMul decision
  let beforeAffine := enterAffine child.mulOut
  have selected := h.site entry d valid
  have sp : t.sp = s.sp - 384#64 := result.sp.trans selected.sp
  have localSP : child.mulOut.sp = s.sp - 384#64 := child.mulSP.trans selected.sp
  have out : outputRegion t = publicOutput s := by rw [outputRegion, publicOutput, result.destination, outRegister]
  have xy : affineRegion t = regionSlice (completeStack s) 1152 64 := by
    rw [affineRegion, sp, localSlice s (offset := 224) (size := 64) (by decide)]
  have saved : restoreRegion t = spills s := by
    rw [restoreRegion, sp, spills]
    change (⟨s.sp - 384#64 + 288#64, 96⟩ : Region) = ⟨s.sp - 96#64, 96⟩
    congr 1
    bv_omega
  have geom := (affine_entry_effect child.mulPC).layout localSP
  have affineStack : callStack beforeAffine = regionSlice (completeStack s) 608 320 := by
    rw [geom.stack, childStackSlice s (by decide : 320 ≤ 928)]
  have affineOutput : callOutput beforeAffine = regionSlice (completeStack s) 1152 64 := by
    rw [geom.output, localSlice s (offset := 224) (size := 64) (by decide)]
  have mulStack : stack (execute mulBranch site) = regionSlice (completeStack s) 0 928 := by
    rw [selected.childStack, childStackSlice s (by decide : 928 ≤ 928)]
  have mulOutput : destination (execute mulBranch site) = regionSlice (completeStack s) 1056 96 := by
    rw [selected.childOutput, localSlice s (offset := 128) (size := 96) (by decide)]
  have full := stackRegion_valid _ _ h.available
  have prep : (⟨decision.sp, 128⟩ : Region) = regionSlice (completeStack s) 928 128 := by
    rw [d.stack]
    simpa only [BitVec.add_zero] using localSlice s (offset := 0) (size := 128) (by decide)
  have prepValid : (⟨decision.sp, 128⟩ : Region).Valid := by
    rw [prep]
    exact regionSlice_valid _ _ _ full (by change 1056 ≤ 1312; decide)
  have spillDisjoint (o n : Nat) (fit : o + n ≤ 1216) :
      (regionSlice (completeStack s) o n).Disjoint (spills s) := by
    rw [preservedSpillsSlice]
    exact regionSlices_disjoint _ _ _ _ _ full fit (by change 1312 ≤ 1312; decide)
  have spare (p : Addr) (saved : (spills s).Contains p) :
      t.mem.cells p = (frameMem s 96).cells p := by
    have noAffine : ¬ (affineScope beforeAffine).exclusive p := by
      change ¬ ((callStack beforeAffine).Contains p ∨ (callOutput beforeAffine).Contains p)
      rw [affineStack, affineOutput]
      exact fun hit => hit.elim (fun before => spillDisjoint 608 320 (by decide) p ⟨before, saved⟩)
        (fun before => spillDisjoint 1152 64 (by decide) p ⟨before, saved⟩)
    have noMul : ¬ (scopeAt (mulBase base) (execute mulBranch site)).exclusive p := by
      change ¬ ((stack (execute mulBranch site)).Contains p ∨ (destination (execute mulBranch site)).Contains p)
      rw [mulStack, mulOutput]
      exact fun hit => hit.elim (fun before => spillDisjoint 0 928 (by decide) p ⟨before, saved⟩)
        (fun before => spillDisjoint 1056 96 (by decide) p ⟨before, saved⟩)
    have noPrep : ¬ (⟨decision.sp, 128⟩ : Region).Contains p := by
      rw [prep]
      exact fun hit => spillDisjoint 928 128 (by decide) p ⟨hit, saved⟩
    rw [child.terminalFrame p noAffine, child.mulFrame.outside p noMul, selected.push,
      selected.effect.frame_within 128 (by decide) prepValid p noPrep, d.memory]
  have read (p : Addr) (before : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
    apply child.terminalRead
    apply child.mulFrame.read
    rw [selected.push]
    exact prepare_read d selected.effect before
  have write (p : Addr) (before : s.mem.canWrite p 1 = true) : t.mem.canWrite p 1 = true := by
    rw [child.terminalWrite, child.mulFrame.write, selected.push, prepare_write d selected.effect]
    exact before
  have xySubset : ∀ p, (affineRegion t).Contains p → (completeStack s).Contains p := by
    rw [xy]
    exact regionSlice_inside _ _ _ full (by change 1216 ≤ 1312; decide)
  have restoreSubset : ∀ p, (restoreRegion t).Contains p → (completeStack s).Contains p := by
    rw [saved]
    exact h.spillInside
  refine {
    aligned := ?_
    loaded := child.terminalCode _ child.argsLoaded
    affineValid := ?_
    affineRead := fun p hp => read p (h.stackRead p (xySubset p hp))
    restoreValid := ?_
    restoreRead := fun p hp => read p (h.stackRead p (restoreSubset p hp))
    outputValid := out.symm ▸ output.valid
    outputWrite := ?_
    outputAffine := ?_
    outputRestore := ?_
    outputCode := out.symm ▸ output.codeAway
    restoredBase := congrArg Region.base saved
    restoreSaved := ?_
  }
  · change (t.sp &&& 15#64 == 0#64) = true
    rw [sp]
    exact beq_iff_eq.mpr (mask_aligned _ (stackRegion_aligned _ 384 entry.aligned (by decide) entry.available))
  · rw [xy]
    exact regionSlice_valid _ _ _ full (by change 1216 ≤ 1312; decide)
  · rw [saved, preservedSpillsSlice]
    exact regionSlice_valid _ _ _ full (by change 1312 ≤ 1312; decide)
  · rw [out]
    exact fun p hp => write p (output.write p hp)
  · rw [out]
    exact fun p hp => output.stackAway p ⟨xySubset p hp.2, hp.1⟩
  · rw [out]
    exact fun p hp => output.stackAway p ⟨restoreSubset p hp.2, hp.1⟩
  · rw [saved]
    exact spare

end Discv5.Imported.Secp256k1PublicKey.ARM64
