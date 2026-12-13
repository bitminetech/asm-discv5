import ImportedProofs.Secp256k1PointAdd.RISCV64.Admission

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModMul.RISCV64 (Footprints stackRegion resultRegion leftRegion rightRegion constantRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Secp256k1PointAffine.RISCV64 (limbs_region read64_agree)
open ARM64 (SlotMap readMap applyMap)

theorem table_value {base : Addr} {inv : Invocation base} {s : CPU} {pc}
    (state : BodyState inv s pc) :
    ValueAt s.mem (modulus base).base = prime ∧
    (s.mem.read64 ((modulus base).base + 32#64)).toNat = 0xd838091dd2253531 := by
  have cells (p : Addr) (hit : (modulus base).Contains p) : s.mem.cells p = inv.cpu.mem.cells p :=
    state.frame p (fun bad => inv.stackModulus p ⟨bad, hit⟩)
  let region := regionSlice (modulus base) 0 32
  have baseEq : region.base = (modulus base).base := by
    change (modulus base).base + 0#64 = _
    rw [BitVec.add_zero]
  have value := limbs_region (m := s.mem) (n := inv.cpu.mem) (r := region) rfl
    (regionSlice_valid _ _ _ inv.modulusRead.extent (by decide : 0 + 32 ≤ 40))
    (fun p hit => cells p (regionSlice_inside _ _ _ inv.modulusRead.extent (by decide : 0 + 32 ≤ 40) p hit))
  rw [baseEq] at value
  constructor
  · exact (congrArg Words.value value).trans inv.modulusValue
  · rw [← inv.inverseValue]
    apply congrArg BitVec.toNat
    apply read64_agree
    intro i hi
    apply cells
    rw [show 32#64 = BitVec.ofNat 64 32 by rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ inv.modulusRead.extent _ (by change 32 + i < 40; omega)

theorem operand_value {base : Addr} {inv : Invocation base} {s : CPU} {pc} {map : SlotMap}
    (state : BodyState inv s pc) (view : LocalView inv.cpu s.mem map)
    (operand : Operand) {v : FieldElement} (found : readMap map operand = some v) :
    let value := ValueAt s.mem (operandPointer s operand)
    value < prime ∧ montgomeryDecode value = v := by
  rw [operand_region state.pointers]
  cases operand with
  | localSlot slot => exact view slot v found
  | b3 =>
    have equal := limbs_region (m := s.mem) (n := inv.cpu.mem) (r := b3 base) rfl inv.b3Read.extent
      (fun p hit => state.frame p (fun bad => inv.stackB3 p ⟨bad, hit⟩))
    have data : ValueAt s.mem (b3 base).base = 0x1500005025 :=
      (congrArg Words.value equal).trans inv.b3Value
    change some (21 : FieldElement) = some v at found
    rw [← Option.some.inj found, data]
    exact ⟨b3_reduced, b3_decodes⟩

theorem scratch_apart {s : CPU} (extent : (stack s).Valid) (slot : Slot) :
    (childDataStack s).Disjoint (slotRegion s slot) := by
  exact regionSlices_disjoint _ 0 32 _ 32 extent (by omega)
    (Nat.le_trans (slot_fit slot) (by decide : 480 ≤ 592))

theorem child_footprints {base : Addr} {inv : Invocation base} {s t : CPU} {stage : Stage} {off : Nat}
    (p : Pointers inv s) (c : Called stage base off s t) : Footprints t := by
  have extent := inv.stackRead.extent
  have nested : (childDataStack inv.cpu).Valid := regionSlice_valid _ _ _ extent (by decide : 0 + 32 ≤ 592)
  have inside (addr : Addr) (hit : (childDataStack inv.cpu).Contains addr) : (stack inv.cpu).Contains addr :=
    regionSlice_inside _ _ _ extent (by decide : 0 + 32 ≤ 592) addr hit
  have operands (operand : Operand) : (operandRegion base inv.cpu operand).Valid ∧
      (childDataStack inv.cpu).Disjoint (operandRegion base inv.cpu operand) := by
    cases operand with
    | localSlot i => exact ⟨slot_valid extent i, scratch_apart extent i⟩
    | b3 => exact ⟨inv.b3Read.extent, fun a h => inv.stackB3 a ⟨inside a h.1, h.2⟩⟩
  have tStack := child_stack_base (p.called c)
  have tOutput := result_region p c
  have tLeft := left_region p c
  have tRight := right_region p c
  have tTable := table_region p c
  constructor
  · rw [tStack]; exact nested
  · rw [tOutput]; exact slot_valid extent _
  · rw [tLeft]; exact (operands _).1
  · rw [tRight]; exact (operands _).1
  · rw [tTable]; exact inv.modulusRead.extent
  · rw [tStack, tOutput]; exact scratch_apart extent _
  · rw [tStack, tLeft]; exact (operands _).2
  · rw [tStack, tRight]; exact (operands _).2
  · rw [tStack, tTable]; exact fun a h => inv.stackModulus a ⟨inside a h.1, h.2⟩

end Discv5.Imported.Secp256k1PointAdd.RISCV64
