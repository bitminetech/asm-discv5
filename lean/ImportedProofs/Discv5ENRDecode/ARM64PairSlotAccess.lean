import ImportedProofs.Discv5ENRDecode.ARM64PairProjection
import ImportedProofs.Discv5ENRDecode.ARM64PairMemory

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_write)
open Discv5.Zero.ARM64 (Within)
open Rlp.Layout Rlp.Reference

theorem sliceInRegion {region : Region} (valid : region.Valid) {off n : Nat}
    (fit : off + n ≤ region.bytes) {a : BitVec 64}
    (inside : Within (region.base + BitVec.ofNat 64 off) n a) : region.Contains a := by
  obtain ⟨i, hi, rfl⟩ := inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

theorem pairSlotAccess_ofTable {base : BitVec 64} {target : Callee → BitVec 64}
    {s : State} {out table : Region} {rows : Array Record} {atSlot i : Nat}
    (layout : ItemsAt s.mem.read8 table 24 rows)
    (tableGrants : PublishedTable s.mem table rows)
    (rowPtr : s.readReg64 .x12 = pairTableAddress table i) (rowIndex : i < rows.size)
    (outPtr : s.readReg64 .x17 = out.base + BitVec.ofNat 64 atSlot)
    (outValid : out.Valid) (outFit : atSlot + 24 ≤ out.bytes)
    (write : ∀ a, out.Contains a → s.mem.canWrite a 1 = true)
    (separate : table.Disjoint out)
    (outsideCode : ∀ j < (program base target).code.length,
      ¬ out.Contains (base + BitVec.ofNat 64 j)) :
    PairSlotAccess base target s := by
  have row := pairTableRow layout tableGrants rowIndex
  have grant (j : Nat) (fit : j + 4 ≤ 24) :
      s.mem.canWrite (s.readReg64 .x17 + BitVec.ofNat 64 j) 4 = true := by
    rw [outPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ out outValid write _ 4 (by omega)
  have head := row.readable 0
  change s.mem.canRead (pairTableAddress table i + 0#64) 8 = true at head
  rw [BitVec.add_zero] at head
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, grant 4 (by decide), grant 8 (by decide),
    grant 12 (by decide), grant 16 (by decide)⟩
  · intro j hi inside
    exact outsideCode j hi (sliceInRegion outValid outFit (outPtr ▸ inside))
  · intro j hi inside
    have inOut := sliceInRegion outValid outFit (outPtr ▸ inside)
    rw [rowPtr, pairTableAddress_lane] at inOut
    have extent := layout.1.2.2.2.1
    exact separate _ ⟨caller_region_contains_offset _ layout.1.1.1 (24 + 32 * i + j) (by omega), inOut⟩
  · rwa [rowPtr]
  · rw [rowPtr]
    exact row.readable 1
  · rw [rowPtr]
    exact row.readable 2
  · have h := grant 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h

end Discv5.ENRDecode.ARM64
