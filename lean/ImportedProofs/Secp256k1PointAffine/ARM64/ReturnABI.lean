import ImportedProofs.Secp256k1PointAffine.ARM64.FunctionalReplay

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word savedRegister read64_eq_of_cells)
open Crypto.P256.ModPow.ARM64 (cells_preserved)
open Crypto.P256.ModMul.ARM64 (Operands)

attribute [local irreducible] ProductSite.result powerEntry entryState

private theorem ProductSite.keepsCells (site : ProductSite) (s : Arm64.State)
    (operands : Operands (site.callee s)) (geom : OutputGeometry s) (p : Word)
    (away : ¬ (site.destinationSlot.region s).Contains p) :
    (site.result s).mem.cells p = s.mem.cells p := by
  obtain ⟨words, wrote, _⟩ := site.memory_effect s operands
  rw [site.argument_slots] at wrote
  rw [wrote]
  exact cells_preserved s.mem (site.destinationSlot.region s) words p (Nat.le_refl 32) (geom.valid _) away

theorem suffix_keeps_cells (s : Arm64.State) (geom : OutputGeometry s) (grants : SuffixGrants s)
    (p : Word) (awayX : ¬ (CoordinateSlot.outputX.region s).Contains p)
    (awayY : ¬ (CoordinateSlot.outputY.region s).Contains p) :
    (exitEntry s).mem.cells p = s.mem.cells p := by
  have gx := geom.advance .xProduct
  have gxx := gx.advance .xDecode
  have gxy := gxx.advance .yProduct
  have away1 : ¬ (CoordinateSlot.outputX.region (xDecodeEntry s)).Contains p := by
    rw [xDecodeEntry, ProductSite.result_region]
    exact awayX
  have away2 : ¬ (CoordinateSlot.outputY.region (yProductEntry s)).Contains p := by
    rw [yProductEntry, ProductSite.result_region, xDecodeEntry, ProductSite.result_region]
    exact awayY
  have away3 : ¬ (CoordinateSlot.outputY.region (yDecodeEntry s)).Contains p := by
    rw [yDecodeEntry, ProductSite.result_region]
    exact away2
  have writesX := ProductSite.xProduct.keepsCells s grants.xProduct geom p awayX
  have decodesX := ProductSite.xDecode.keepsCells (xDecodeEntry s) grants.xDecode gx p away1
  have writesY := ProductSite.yProduct.keepsCells (yProductEntry s) grants.yProduct gxx p away2
  have decodesY := ProductSite.yDecode.keepsCells (yDecodeEntry s) grants.yDecode gxy p away3
  exact decodesY.trans (writesY.trans (decodesX.trans writesX))

theorem WrapperEntry.savedCells {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) (grants : SuffixGrants first.out)
    (p : Word) (saved : (saveRegion s).Contains p) :
    (exitEntry first.out).mem.cells p = (frameMem s 96#64).cells p := by
  have regs := first.registers
  have stack := h.stack.toReadable.valid
  have output := h.output.toReadable.valid
  have stackHit := h.saveInside p saved
  have offOutput : ¬ (callOutput s).Contains p := fun hit => h.stackOutput p ⟨stackHit, hit⟩
  have noX : ¬ (CoordinateSlot.outputX.region first.out).Contains p := by
    rw [regs.region]
    exact fun hit => offOutput (regionSlice_inside _ 0 32 output (by change _ ≤ 64; decide) p hit)
  have noY : ¬ (CoordinateSlot.outputY.region first.out).Contains p := by
    rw [regs.region]
    exact fun hit => offOutput (regionSlice_inside _ 32 32 output (by change _ ≤ 64; decide) p hit)
  have awayPower : ¬ (regionSlice (callStack s) 0 192).Contains p := by
    intro overlap
    exact regionSlices_disjoint _ 0 192 224 96 stack (by decide) (by change _ ≤ 320; decide) p
      ⟨overlap, save_slice s ▸ saved⟩
  have awayOne : ¬ (oneRegion s).Contains p := by
    intro overlap
    exact regionSlices_disjoint _ 192 32 224 96 stack (by decide) (by change _ ≤ 320; decide) p
      ⟨one_slice s ▸ overlap, save_slice s ▸ saved⟩
  have validOne : (oneRegion s).Valid := by
    rw [one_slice]
    exact regionSlice_valid _ _ _ stack (by change _ ≤ 320; decide)
  calc
    _ = first.out.mem.cells p := suffix_keeps_cells _ (h.outputGeometry regs) grants p noX noY
    _ = (powerEntry s).mem.cells p := h.afterPower_frame first p (.inr (.inl stackHit)) awayPower
    _ = (frameMem s 96#64).cells p := by
      rw [power_entry_memory, (entry_effect s h.entryGrants).memory]
      exact cells_preserved _ (oneRegion s) _ _ (Nat.le_refl 32) validOne awayOne

structure WrapperReturned (s t : Arm64.State) : Prop where
  live : t.status = .Running
  stack : t.sp = s.sp
  pc : t.pc = s.readReg64 .lr
  preserved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

theorem WrapperEntry.returnABI {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) (grants : SuffixGrants first.out)
    (exitGrants : ExitGrants (exitEntry first.out)) :
    WrapperReturned s (runDecoded exit (exitEntry first.out)) := by
  have regs := first.registers
  have finalSp : (exitEntry first.out).sp = s.sp - 160#64 := by
    rw [exitEntry, ProductSite.stack, yDecodeEntry, ProductSite.stack, yProductEntry, ProductSite.stack,
      xDecodeEntry, ProductSite.stack, regs.stack]
    rfl
  have saveBase : (exitEntry first.out).sp + 64#64 = (saveRegion s).base := by
    rw [finalSp]
    change s.sp - 160#64 + 64#64 = s.sp - 96#64
    bv_omega
  have savedValid : (saveRegion s).Valid := by
    rw [save_slice]
    exact regionSlice_valid _ _ _ h.stack.toReadable.valid (by change _ ≤ 320; decide)
  have word (i : Fin 12) :
      (exitEntry first.out).mem.read64 ((saveRegion s).base + BitVec.ofNat 64 (8 * i.val)) =
        s.readReg64 (savedRegister i.val) := by
    calc
      _ = (frameMem s 96#64).read64 ((saveRegion s).base + BitVec.ofNat 64 (8 * i.val)) := by
        apply read64_eq_of_cells
        intro j
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        apply h.savedCells first grants
        exact caller_region_contains_offset _ savedValid _ (by have := i.isLt; have := j.isLt; change _ < 96; omega)
      _ = _ := by
        unfold frameMem saveRegion
        exact writeWords_word _ _ _ 12 _ i.isLt (by decide)
  have done := exit_effect _ exitGrants
  refine ⟨grants.returns, ?_, ?_, ?_⟩
  · rw [done.stack, finalSp, BitVec.sub_add_cancel]
  · rw [done.pc, show (exitEntry first.out).sp + 72#64 = (exitEntry first.out).sp + 64#64 + 8#64 by bv_omega, saveBase]
    exact word ⟨1, by decide⟩
  · intro i
    rw [done.saved i, saveBase]
    exact word i

end Discv5.Imported.Secp256k1PointAffine.ARM64
