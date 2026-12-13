import ImportedProofs.Secp256k1PublicKey.ARM64.SuccessReturn
import ImportedProofs.Secp256k1PublicKey.ARM64.EntryMemory

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (Memory State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset
  caller_outside_delta canRead_write8 codeLoaded_iff)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_outside read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open Secp256k1PointAdd.ARM64 (Readable Writable read_block write_block read_limbs_eq)

def outputRegion (s : State) : Region := ⟨s.readReg64 .x20, 33⟩
def restoreRegion (s : State) : Region := ⟨s.sp + 288#64, 96⟩
def affineRegion (s : State) : Region := ⟨s.sp + 224#64, 64⟩

theorem publication_frame (s : State) (valid : (outputRegion s).Valid) (p : Addr)
    (outside : ¬ (outputRegion s).Contains p) :
    (publishedMemory s).cells p = s.mem.cells p := by
  let shifted : Region := ⟨s.readReg64 .x20 + 1#64, 32⟩
  have tailValid : shifted.Valid := Crypto.HMACSHA256.regionSlice_valid (outputRegion s) 1 32 valid (by change 1 + 32 ≤ 33; decide)
  have tailApart : ¬ shifted.Contains p :=
    fun hit => outside (Crypto.HMACSHA256.regionSlice_inside (outputRegion s) 1 32 valid (by change 1 + 32 ≤ 33; decide) p hit)
  have firstApart : p ≠ s.readReg64 .x20 := by
    rintro rfl
    exact outside (by simpa [outputRegion] using caller_region_contains_offset (outputRegion s) valid 0 (by change 0 < 33; decide))
  change (Crypto.HMACSHA256.ARM64.writeWords (tagWrite s) shifted.base _ 4).cells p = _
  rw [writeWords_outside _ _ _ _ _ (caller_outside_delta shifted tailValid p tailApart)]
  simp [tagWrite, Arm64.Memory.write8, firstApart]

structure FinishResources (base : Addr) (initial s : State) : Prop where
  aligned : s.spAligned = true
  loaded : (program base).CodeLoaded s.mem
  affineValid : (affineRegion s).Valid
  affineRead : Readable (affineRegion s) s.mem
  restoreValid : (restoreRegion s).Valid
  restoreRead : Readable (restoreRegion s) s.mem
  outputValid : (outputRegion s).Valid
  outputWrite : Writable (outputRegion s) s.mem
  outputAffine : (outputRegion s).Disjoint (affineRegion s)
  outputRestore : (outputRegion s).Disjoint (restoreRegion s)
  outputCode : (outputRegion s).Disjoint (text (program base))
  restoredBase : (restoreRegion s).base = (spills initial).base
  restoreSaved : ∀ p, (restoreRegion s).Contains p → s.mem.cells p = (frameMem initial 96).cells p

set_option maxRecDepth 15000 in
theorem FinishResources.admission {base : Addr} {initial s : State} (h : FinishResources base initial s) :
    SuccessReturnAdmission base initial s := by
  have srcX (p : Addr) (inRange : (affineRegion s).Contains p) : p ≠ s.readReg64 .x20 := by
    rintro rfl
    apply h.outputAffine _ ⟨?_, inRange⟩
    simpa [outputRegion] using caller_region_contains_offset (outputRegion s) h.outputValid 0 (by change 0 < 33; decide)
  have tagRead : Readable (affineRegion s) (tagWrite s) :=
    fun p inside => canRead_write8 _ _ _ _ _ (h.affineRead p inside)
  have xValue := read_limbs_eq (m := tagWrite s) (n := s.mem) (affineRegion s) h.affineValid 0 (by change 0 + 32 ≤ 64; decide)
    (fun p hp => by simp [tagWrite, Arm64.Memory.write8, srcX p hp])
  have y := caller_region_read _ _ h.affineValid h.affineRead 32 8 (by change 32 + 8 ≤ 64; decide)
  have restored : Readable (restoreRegion s) (publishedMemory s) := by
    intro p hp
    unfold publishedMemory
    exact writeWords_canRead _ _ _ 4 _ _ (canRead_write8 _ _ _ _ _ (h.restoreRead p hp))
  refine ⟨h.loaded, h.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [affineRegion, BitVec.add_assoc] using y
  · simpa [outputRegion] using caller_region_write _ _ h.outputValid h.outputWrite 0 1 (by change 0 + 1 ≤ 33; decide)
  · exact write_block h.outputValid h.outputWrite 1 (by change 1 + 32 ≤ 33; decide)
  · simpa [affineRegion] using read_block h.affineValid tagRead 0 (by change 0 + 32 ≤ 64; decide)
  · simpa [affineRegion] using xValue
  · intro i
    exact caller_region_read _ _ h.restoreValid restored (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    change (publishedMemory s).read64 ((restoreRegion s).base + _) = (frameMem initial 96).read64 ((spills initial).base + _)
    rw [← h.restoredBase]
    apply read64_eq_of_cells
    intro j
    have loc : (restoreRegion s).Contains
        ((restoreRegion s).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ h.restoreValid _ (by change _ < 96; have := i.isLt; have := j.isLt; omega)
    exact (publication_frame s h.outputValid _ (fun hit => h.outputRestore _ ⟨hit, loc⟩)).trans
      (h.restoreSaved _ loc)
  · have load := codeLoaded_iff.mp h.loaded
    apply codeLoaded_iff.mpr
    refine ⟨load.1, load.2.1, ?_⟩
    intro i within
    have inside := caller_region_contains_offset (text (program base)) load.2.1 i within
    have cell := publication_frame s h.outputValid _ (fun hit => h.outputCode _ ⟨hit, inside⟩)
    change (publishedMemory s).cells ((program base).base + BitVec.ofNat 64 i) = s.mem.cells _ at cell
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, cell] using load.2.2 i within

end Discv5.Imported.Secp256k1PublicKey.ARM64
