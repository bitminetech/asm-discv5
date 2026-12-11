import ImportedProofs.Discv5RandomRISCV64.Slots

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.Reseed.RISCV64 (read64_write64 SamePermission)

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem staged_counter (linked : LinkedImage) (s : CPU) (apart : scratchApart s) :
    (staged linked s).mem.read64 (s.reg 9 + 144#64) = goldWord s 32 + 1#64 := by
  rw [stage_table linked s apart,read64_write64]
  rfl

theorem staged_same_permission (linked : LinkedImage) (s : CPU) : SamePermission s (staged linked s) := by
  have preserves (ops : List Instruction) (t : CPU) : SamePermission t (run ops t) := by
    induction ops generalizing t with
    | nil => exact fun _ => rfl
    | cons i tail ih =>
      intro a
      exact (Discv5.Reseed.RISCV64.step_keeps_permissions i t a).trans (ih (i.step t) a)
  exact preserves _ s

theorem staged_keeps_byte (linked : LinkedImage) (s : CPU) (apart : scratchApart s) (p : Addr)
    (stack : ∀ o ∈ payloadSlots, ∀ i : Fin 8, p ≠ s.reg 2 + BitVec.ofNat 64 (o + i.val))
    (counter : ∀ i : Fin 8, p ≠ s.reg 9 + BitVec.ofNat 64 (144 + i.val)) :
    (staged linked s).mem.read8 p = s.mem.read8 p := by
  have unfoldWrites (l : List Nat) (m : Memory) (valid : ∀ o ∈ l, o ∈ payloadSlots) :
      (l.foldl (putSlot s) m).read8 p = m.read8 p := by
    induction l generalizing m with
    | nil => rfl
    | cons o tail ih =>
      rw [List.foldl_cons,ih _ (fun u h => valid u (List.mem_cons_of_mem _ h))]
      apply read8_write64_outside_ne
      intro i
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact stack o (valid o List.mem_cons_self) i
  rw [stage_table linked s apart]
  refine (read8_write64_outside_ne _ _ _ _ ?_).trans (unfoldWrites payloadSlots s.mem (fun _ h => h))
  intro i
  change p ≠ s.reg 9 + BitVec.ofNat 64 144 + BitVec.ofNat 64 i.val
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact counter i

theorem staged_key (linked : LinkedImage) (s : CPU) (apart : scratchApart s) (i : Fin 32) :
    (staged linked s).mem.read8 (s.reg 9 + BitVec.ofNat 64 (112 + i.val)) =
      s.mem.read8 (s.reg 9 + BitVec.ofNat 64 (112 + i.val)) := by
  have slots : ∀ o ∈ payloadSlots, o + 8 ≤ 208 := by decide +kernel
  refine staged_keeps_byte linked s apart _ ?_ ?_
  · intro o member j h
    have fit := slots o member
    have := i.isLt
    have := j.isLt
    exact apart _ (by omega) _ (by omega) h.symm
  · intro j equal
    have := i.isLt
    have idx := congrArg (fun a : Addr => a - s.reg 9) equal
    change s.reg 9 + BitVec.ofNat 64 (112 + i.val) - s.reg 9 =
      s.reg 9 + BitVec.ofNat 64 (144 + j.val) - s.reg 9 at idx
    rw [BitVec.add_comm (s.reg 9), BitVec.add_sub_cancel,
      BitVec.add_comm (s.reg 9),BitVec.add_sub_cancel] at idx
    have nums := congrArg BitVec.toNat idx
    have := j.isLt
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 112 + i.val < 2^64),
      Nat.mod_eq_of_lt (by omega : 144 + j.val < 2^64)] at nums
    omega

end Discv5.Random.RISCV64
