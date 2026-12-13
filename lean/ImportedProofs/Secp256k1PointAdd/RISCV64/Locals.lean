import ImportedProofs.Secp256k1PointAdd.RISCV64.Geometry
import ImportedProofs.Secp256k1PointAdd.ARM64.Locals

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (Addr CPU Memory)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open ARM64 (SlotMap applyMap readMap initialMap)

theorem frame_base (s : CPU) : (stack s).base + 32#64 = s.reg 2 - 560#64 := by
  change s.reg 2 - 592#64 + 32#64 = _
  bv_omega

theorem slot_base (s : CPU) (slot : Slot) :
    (slotRegion s slot).base = s.reg 2 - 560#64 + BitVec.ofNat 64 slot.offset := by
  change (stack s).base + BitVec.ofNat 64 (32 + slot.offset) = _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, frame_base]

theorem slots_separate {s : CPU} (extent : (stack s).Valid) {left right : Slot}
    (different : left ≠ right) : (slotRegion s left).Disjoint (slotRegion s right) := by
  apply ARM64.slice_apart extent
    (Nat.le_trans (slot_fit left) (by change 480 ≤ 592; decide)) (Nat.le_trans (slot_fit right) (by change 480 ≤ 592; decide))
  cases left <;> cases right <;> first | exact (different rfl).elim | decide

structure Pointers {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  stack : s.reg 2 = call.cpu.reg 2 - 560#64
  output : s.reg 9 = (destination call.cpu).base
  b3 : s.reg 26 = (RISCV64.b3 base).base
  modulus : s.reg 27 = (RISCV64.modulus base).base

def slotValue (s : CPU) (m : Memory) : Slot → Nat :=
  fun slot => ValueAt m (slotRegion s slot).base

def LocalView (s : CPU) (m : Memory) (slots : SlotMap) : Prop :=
  ∀ slot value, slots slot = some value →
    slotValue s m slot < prime ∧ montgomeryDecode (slotValue s m slot) = value

theorem slot_values_agree {s : CPU} {m n : Memory} (extent : (stack s).Valid) (slot : Slot)
    (same : ∀ p, (slotRegion s slot).Contains p → m.cells p = n.cells p) :
    slotValue s m slot = slotValue s n slot :=
  congrArg Crypto.P256.ModAdd.Words.value
    (Secp256k1PointAffine.RISCV64.limbs_region rfl (slot_valid extent slot) same)

theorem operand_region {base : Addr} {orig : Invocation base} {s : CPU}
    (p : Pointers orig s) (operand : Operand) :
    operandPointer s operand =
      (match operand with
       | .localSlot slot => (slotRegion orig.cpu slot).base
       | .b3 => (b3 base).base) := by
  cases operand with
  | localSlot slot =>
    change s.reg 2 + BitVec.ofNat 64 slot.offset = (slotRegion orig.cpu slot).base
    rw [slot_base, p.stack]
  | b3 => exact p.b3

end Discv5.Imported.Secp256k1PointAdd.RISCV64
