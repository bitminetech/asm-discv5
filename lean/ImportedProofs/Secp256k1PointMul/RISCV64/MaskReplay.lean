import ImportedProofs.Secp256k1PointMul.RISCV64.Mask
import ImportedProofs.Secp256k1PointMul.RISCV64.SelectionLoop

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (Readable)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem limb_value (w : Words) (i : Fin 4) :
    scalarLimb w.value i.val = (match i.val with
      | 0 => w.low | 1 => w.midLow | 2 => w.midHigh | _ => w.high) := by
  apply BitVec.eq_of_toNat_eq
  have l := w.low.isLt
  have ml := w.midLow.isLt
  have mh := w.midHigh.isLt
  have h := w.high.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
  rcases indices with hi | hi | hi | hi <;>
    simp only [scalarLimb, Words.value, Crypto.P256.ModAdd.B, BitVec.toNat_ofNat, hi, Nat.reduceMul,
      Nat.reducePow, Nat.div_one] at * <;> omega

theorem scalar_bound (s : CPU) : scalarAt s < 2 ^ 256 :=
  (readLimbs s.mem (scalar s).base).value_lt

private theorem scalar_at_limb {base : Addr} {s : CPU} (inv : Invocation base)
    (same : ∀ p, (scalar inv.cpu).Contains p → s.mem.cells p = inv.cpu.mem.cells p)
    (sc : s.reg 18 = (scalar inv.cpu).base) (i : Fin 256) :
    s.mem.read64 (limbAddress s i) = scalarLimb (scalarAt inv.cpu) (i.val / 64) := by
  have sameWord : s.mem.read64 (limbAddress s i) =
      inv.cpu.mem.read64 ((scalar inv.cpu).base + BitVec.ofNat 64 (8*(i.val / 64))) := by
    rw [limbAddress, sc]
    apply Secp256k1PointAffine.RISCV64.read64_agree
    intro byte valid
    apply same
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ inv.scalarValid _ (by change 8 * (i.val / 64) + byte < 32; have := scalar_limb_fits i; omega)
  rw [sameWord]
  let index : Fin 4 := ⟨i.val / 64, by have := i.isLt; omega⟩
  change _ = scalarLimb (readLimbs inv.cpu.mem (scalar inv.cpu).base).value index.val
  rw [limb_value]
  change inv.cpu.mem.read64 ((scalar inv.cpu).base + BitVec.ofNat 64 (8 * index.val)) = _
  have indices : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 ∨ index.val = 3 := by
    have := index.isLt
    omega
  rcases indices with hi | hi | hi | hi <;> simp [hi, readLimbs]

structure Masked {base : Addr} (s t : CPU) (bit : Bool) : Prop where
  control : SelectInput base t bit
  memory : t.mem = s.mem
  retained : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → t.reg r = s.reg r

theorem execute_mask {base : Addr} {inv : Invocation base} {s : CPU}
    (pc : s.pc = base + 0xae#64) (memory : LiveMemory inv s)
    (index : Fin 256) (counter : s.reg 19 = BitVec.ofNat 64 index.val)
    (sc : s.reg 18 = (scalar inv.cpu).base)
    (same : ∀ p, (scalar inv.cpu).Contains p → s.mem.cells p = inv.cpu.mem.cells p)
    (rights : Readable s.mem (scalar inv.cpu)) :
    Masked (base := base) s (execute maskCode s) ((scalarAt inv.cpu).testBit index.val) ∧
      Replay (familyAt base) s (observations maskCode s) (execute maskCode s) := by
  have data := mask_grants s index counter (by
    rw [limbAddress, sc]
    exact rights.window _ (by omega) (scalar_limb_fits index))
  have effect := mask_effect s index (scalarAt inv.cpu) counter (scalar_at_limb inv same sc index)
  refine ⟨?_, fragment_replay mask_decodes pc memory.loaded (memory.code_grants .wrapper) data⟩
  rw [effect]
  refine ⟨⟨?_, ?_, ?_⟩, rfl, ?_⟩
  · change s.pc + 26#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
  · simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
  · intro r d5 d6
    by_cases zero : r = 0
    · subst r
      rfl
    · simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, zero, if_false]
      rw [if_neg (show r ≠ 6 from d6), if_neg (show r ≠ 5 from d5)]

end Discv5.Imported.Secp256k1PointMul.RISCV64
