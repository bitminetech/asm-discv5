import ImportedProofs.Secp256k1PointMul.RISCV64.EntryReplay
import ImportedProofs.Secp256k1PointMul.RISCV64.Borrow

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (CPU Addr Memory Access Width)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.Keccak256 (byteLength)
open Secp256k1PointDouble (prime)
open MemoryView (restrictMem view restricted_read restricted_write restricted_exec restricted_scope restricted_read64)

set_option maxRecDepth 16000

theorem core_size {base : Addr} (inv : Invocation base) : (coreSP inv.cpu).toNat ≥ 592 := by
  change 592 ≤ (inv.cpu.reg 2 - 400#64).toNat
  have bound := inv.stackSize
  change 992 ≤ (inv.cpu.reg 2).toNat at bound
  rw [BitVec.toNat_sub_of_le (by change 400 ≤ (inv.cpu.reg 2).toNat; omega)]
  change 592 ≤ (inv.cpu.reg 2).toNat - 400
  omega

theorem core_alignment {base : Addr} (inv : Invocation base) : (coreSP inv.cpu).toNat % 16 = 0 := by
  unfold coreSP
  have bound := inv.stackSize
  change 992 ≤ (inv.cpu.reg 2).toNat at bound
  rw [BitVec.toNat_sub_of_le (by change 400 ≤ (inv.cpu.reg 2).toNat; omega)]
  have alignment := inv.stackAligned
  change (inv.cpu.reg 2).toNat % 16 = 0 at alignment
  change ((inv.cpu.reg 2).toNat - 400) % 16 = 0
  omega

theorem local_alignment {base : Addr} (inv : Invocation base) (slot : Local) :
    (localRegion inv.cpu slot).base.toNat % 8 = 0 := by
  rw [local_base, BitVec.toNat_add, BitVec.toNat_ofNat]
  have aligned := core_alignment inv
  cases slot <;> simp only [Local.offset, Nat.reduceSub, Nat.mod_eq_of_lt (by decide : 0 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 96 < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 192 < 2 ^ 64)] <;> omega

theorem nested_alignment {base : Addr} (inv : Invocation base) {bytes : Nat}
    (fits : bytes ≤ 592) (multiple : bytes % 8 = 0) : (nested inv.cpu bytes).base.toNat % 8 = 0 := by
  have room := core_size inv
  have align := core_alignment inv
  rw [nested_base inv.cpu fits, BitVec.toNat_sub_of_le, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : bytes < 2 ^ 64)]
  · omega
  · change (BitVec.ofNat 64 bytes).toNat ≤ (coreSP inv.cpu).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bytes < 2 ^ 64)]
    omega

theorem nested_apart_local {base : Addr} (inv : Invocation base) {bytes : Nat}
    (fits : bytes ≤ 592) (slot : Local) : (nested inv.cpu bytes).Disjoint (localRegion inv.cpu slot) :=
  regionSlices_disjoint _ _ _ _ _ (stack_valid inv) (by cases slot <;> simp [Local.offset] <;> omega)
    (by change slot.offset + 96 ≤ 992; cases slot <;> decide)

theorem local_apart {base : Addr} (inv : Invocation base) (a b : Local) (ne : a ≠ b) :
    (localRegion inv.cpu a).Disjoint (localRegion inv.cpu b) := by
  have ordered (x y : Local) (before : x.offset + 96 ≤ y.offset) :
      (localRegion inv.cpu x).Disjoint (localRegion inv.cpu y) :=
    regionSlices_disjoint _ _ _ _ _ (stack_valid inv) before (by change y.offset + 96 ≤ 992; cases y <;> decide)
  cases a <;> cases b <;> first
  | exact fun _ _ => ne rfl
  | exact ordered _ _ (by decide)
  | exact fun p h => ordered _ _ (by decide) p ⟨h.2,h.1⟩

theorem readonly_field {m n : Memory} {r : Region} (valid : r.Valid) (off : Nat) (fits : off + 32 ≤ r.bytes)
    (same : ∀ p, r.Contains p → m.cells p = n.cells p) :
    ValueAt m (r.base + BitVec.ofNat 64 off) = ValueAt n (r.base + BitVec.ofNat 64 off) := by
  have w (i : Nat) (hi : i < 4) : m.read64 (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * i)) =
      n.read64 (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * i)) := by
    apply Secp256k1PointAffine.RISCV64.read64_agree
    intro j hj
    apply same
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)
  have low := w 0 (by decide)
  rw [BitVec.add_zero] at low
  unfold ValueAt Secp256k1PointDouble.RISCV64.ValueAt Crypto.P256.ModAdd.RISCV64.readLimbs
  rw [low, w 1 (by decide), w 2 (by decide), w 3 (by decide)]

theorem value_restrict (scope : BorrowScope) (m : Memory) (p : Addr) :
    ValueAt (restrictMem scope m) p = ValueAt m p := by
  simp only [ValueAt, Secp256k1PointDouble.RISCV64.ValueAt, Crypto.P256.ModAdd.RISCV64.readLimbs,
    restricted_read64]

theorem point_restrict (scope : BorrowScope) (m : Memory) (p : Addr) :
    pointAt (restrictMem scope m) p = pointAt m p := by
  change Secp256k1PointDouble.montgomeryPoint (ValueAt (restrictMem scope m) p)
    (ValueAt (restrictMem scope m) (p+32#64)) (ValueAt (restrictMem scope m) (p+64#64)) = _
  rw [value_restrict, value_restrict, value_restrict]
  rfl

theorem read_restrict {scope : BorrowScope} {m : Memory} {r : Region} (read : Readable m r)
    (held : ∀ p, r.Contains p → scope.protected p) : Readable (restrictMem scope m) r := by
  refine ⟨read.extent, read.aligned, ?_⟩
  intro p hp
  rw [restricted_read (scope := scope) (m := m) (p := p) (n := 1) (by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    simpa only [BitVec.add_zero] using held p hp)]
  exact read.bytes p hp

theorem write_restrict {scope : BorrowScope} {m : Memory} {r : Region} (write : Writable m r)
    (held : ∀ p, r.Contains p → scope.exclusive p) : Writable (restrictMem scope m) r := by
  refine ⟨write.extent, write.aligned, ?_⟩
  intro p hp
  rw [restricted_write (scope := scope) (m := m) (p := p) (n := 1) (by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    simpa only [BitVec.add_zero] using held p hp)]
  exact write.bytes p hp

theorem loaded_restrict {I : Type} {images : Images I} {m : Memory} {scope : BorrowScope}
    (original : Loaded images m)
    (code : ∀ i j, j < byteLength (images.bytes i) → ¬scope.exclusive (images.address i + BitVec.ofNat 64 j)) :
    Loaded images (restrictMem scope m) := by
  constructor
  · intro im j hi
    change UInt8.ofBitVec ((restrictMem scope m).read8 _) = _
    rw [MemoryView.restricted_read8]
    exact original.bytes im j hi
  · intro im j hi
    apply Bool.eq_false_of_not_eq_true
    exact fun h => code im j hi ((restricted_scope scope m).write _ h)

theorem Replay.read_byte {I : Type} {images : Images I} {s t : CPU} {events}
    (run : Replay images s events t) {p : Addr} (ok : s.mem.canRead p 1 = true) :
    t.mem.canRead p 1 = true := by
  have allowed : (Access.read p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Width.bytes, Nat.mod_one, true_and] using ok
  simpa [Access.permitted, Width.bytes, Nat.mod_one, true_and] using run.keeps_access (Access.read p .byte) allowed

theorem Replay.write_byte {I : Type} {images : Images I} {s t : CPU} {events}
    (run : Replay images s events t) {p : Addr} (ok : s.mem.canWrite p 1 = true) :
    t.mem.canWrite p 1 = true := by
  have allowed : (Access.write p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Width.bytes, Nat.mod_one, true_and] using ok
  simpa [Access.permitted, Width.bytes, Nat.mod_one, true_and] using run.keeps_access (Access.write p .byte) allowed

end Discv5.Imported.Secp256k1PointMul.RISCV64
