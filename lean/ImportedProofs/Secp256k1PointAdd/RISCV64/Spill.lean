import ImportedProofs.Secp256k1PointAdd.RISCV64.Entry

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants dataGrants_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.P256.ModPow.RISCV64 (allowed_after)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def savedWords (s : CPU) : Nat → Addr := fun i => s.reg (frameSlot i).register

def savedBase (s : CPU) : Addr := s.reg 2 - 560#64 + 448#64

def savedMemory (s : CPU) := writeWords s.mem (savedBase s) (savedWords s) 13

private def savePrefix : Nat → List Op
  | 0 => []
  | n + 1 => savePrefix n ++ [save (frameSlot n)]

private theorem save_prefix_shape : frameSlots.map save = savePrefix 13 := by decide +kernel

private theorem execute_append (ops tail : List Op) (s : CPU) :
    execute (ops ++ tail) s = execute tail (execute ops s) := List.foldl_append

private theorem slot_index (i : Nat) (bound : i < 13) : (frameSlot i).index = i := by
  have check : ∀ j : Fin 13, (frameSlot j.val).index = j.val := by decide +kernel
  exact check ⟨i, bound⟩

private theorem save_prefix (n : Nat) (s : CPU) (bound : n ≤ 13) :
    let t := execute (savePrefix n) s
    (∀ r, t.reg r = s.reg r) ∧
      t.mem = writeWords s.mem (s.reg 2 + 448#64) (savedWords s) n := by
  induction n with
  | zero => exact ⟨fun _ => rfl, rfl⟩
  | succ n ih =>
    have earlier := ih (by omega)
    let t := execute (savePrefix n) s
    let out := (save (frameSlot n)).step t
    rw [savePrefix, execute_append]
    change (∀ r, out.reg r = s.reg r) ∧ out.mem = _
    refine ⟨fun r => earlier.1 r, ?_⟩
    change t.mem.write64 (t.reg 2 + BitVec.ofNat 64 (448 + 8 * (frameSlot n).index))
      (t.reg (frameSlot n).register) = _
    rw [earlier.1 (2 : Reg), earlier.1 (frameSlot n).register, earlier.2, slot_index n (by omega),
      BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl

theorem spill_memory (s : CPU) : (execute spill s).mem = savedMemory s := by
  rw [spill, execute_cons, save_prefix_shape]
  have spec := (save_prefix 13 (reserve.step s) (by decide)).2
  rw [spec, reserve_stack, show (reserve.step s).mem = s.mem from rfl]
  unfold savedMemory
  congr 1
  funext i
  change ((s.advance 4).put 2 (s.reg 2 + (-560#64))).reg (frameSlot i).register = s.reg (frameSlot i).register
  by_cases h : i < 13
  · have exactSlots : ∀ j : Fin 13, (frameSlot j.val).register ≠ 0#5 ∧ (frameSlot j.val).register ≠ 2#5 := by decide +kernel
    obtain ⟨z, other⟩ := exactSlots ⟨i, h⟩
    change (frameSlot i).register ≠ (0 : Reg) at z
    change (frameSlot i).register ≠ (2 : Reg) at other
    rw [Crypto.RISCV64.reg_put, if_neg z, if_neg other]
    rfl
  · rw [Crypto.HMACSHA256.RISCV64.frameSlot, List.getElem?_eq_none (by
      have len : frameSlots.length = 13 := by decide
      omega)]
    rfl

end Discv5.Imported.Secp256k1PointAdd.RISCV64
