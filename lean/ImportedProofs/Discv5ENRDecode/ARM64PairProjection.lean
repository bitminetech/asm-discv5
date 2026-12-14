import ImportedProofs.Discv5ENRDecode.ARM64PairKeyAccess
import ImportedProofs.Discv5ENRDecode.ARM64PairIteration

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Rlp.Layout Rlp.Reference

theorem pairValueIndex_ofTable {s : State} {items : Region} {rows : Array Record}
    (layout : ItemsAt s.mem.read8 items 24 rows)
    (count : s.readReg64 .x24 = BitVec.ofNat 64 rows.size)
    (current : (s.readReg64 .x25).toNat < rows.size)
    (present : pairValuePresent s) :
    (s.readReg64 .x25).toNat + 1 < rows.size := by
  have bound : rows.size < 2 ^ 64 := layout.1.2.2.2.2.2.1
  have room : (s.readReg64 .x25).toNat + 1 < 2 ^ 64 := by omega
  have gate := present.2
  rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, BitVec.toNat_add] at gate
  change ((s.readReg64 .x25).toNat + 1) % 2 ^ 64 < rows.size at gate
  rwa [Nat.mod_eq_of_lt room] at gate

def pairSlotOffset (s : State) : Nat := 136 + 24 * (s.readReg64 .x27).toNat

theorem pairOutputAddress_eq (s : State) :
    pairOutputAddress s = s.readReg64 .x21 + BitVec.ofNat 64 (pairSlotOffset s) := by
  unfold pairOutputAddress pairSlotOffset
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.add_assoc, BitVec.mul_comm]
  rfl

theorem pairSlotOffset_fits {s : State} (present : pairValuePresent s) :
    pairSlotOffset s + 24 ≤ 3208 := by
  have count := present.1
  unfold pairSlotOffset
  omega

theorem pairDispatchValue {base : BitVec 64} {s : State} {row : Record}
    (data : PairTableRow s.mem (s.readReg64 .x12) row) (bytes : row.kind = .bytes) :
    (pairDispatchState base s).readReg64 .x10 =
      s.readReg64 .x22 + BitVec.ofNat 64 row.offset ∧
    (pairDispatchState base s).readReg64 .x11 = BitVec.ofNat 64 row.length := by
  have kind : s.mem.read64 (s.readReg64 .x12) = 1#64 := by
    rw [data.kind, if_pos bytes]
    rfl
  have offset : pairSpanOffset s = BitVec.ofNat 64 row.offset := by
    simpa only [pairSpanOffset, if_pos kind] using data.offset
  have length : pairSpanWidth s = BitVec.ofNat 64 row.length := by
    simpa only [pairSpanWidth, if_pos kind] using data.length
  exact ⟨by simp (config := {decide := true}) [pairDispatchState, dispatchAddress,
    Reg.x10, Reg.x11, Reg.x16, Reg.x22, offset], by
      simp (config := {decide := true}) [pairDispatchState, dispatchAddress,
        Reg.x10, Reg.x11, Reg.x16, length]⟩

end Discv5.ENRDecode.ARM64
