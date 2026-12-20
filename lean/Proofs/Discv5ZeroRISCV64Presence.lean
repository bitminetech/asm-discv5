import Proofs.Discv5ZeroRISCV64Concurrency

namespace Discv5.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Zero.RISCV64
open Discv5.StoreBE.RISCV64 (Placement pointer)

/-- Sail's internal next-PC slot is overwritten before use. -/
def RegisterSlots (s t : RAMMachine) :=
  ∀ r : Register, r ≠ .nextPC → (s.regs.get? r).isSome = true → (t.regs.get? r).isSome = true

theorem RegisterSlots.refl (s : RAMMachine) : RegisterSlots s s := fun _ _ h => h

theorem RegisterSlots.trans {s t u : RAMMachine} (first : RegisterSlots s t)
    (second : RegisterSlots t u) : RegisterSlots s u :=
  fun r valid h => second r valid (first r valid h)

theorem RegisterSlots.write {s t : RAMMachine} (keep : RegisterSlots s t)
    (r : Register) (value : RegisterType r) : RegisterSlots s (put t r value) := by
  intro i hi present
  by_cases same : i = r
  · subst i
    rw [read_put]
    rfl
  · rw [read_put_other _ _ _ _ same]
    exact keep i hi present

theorem RegisterSlots.zero {p : Placement} {ordinary : Address → Prop}
    {base : Address} {s t : RAMMachine} {trace : List Access}
    (entry : Entry p ordinary base s) (run : Completed base s t trace) : RegisterSlots s t := by
  have frame : LoadedFrame p ordinary base s s := ⟨.refl s, .refl ordinary s, entry.loaded⟩
  have span : Span (output s) (pointer s) (count s).toNat := by
    intro i hi
    have bound : (pointer s).toNat + (count s).toNat ≤ 2 ^ 64 := entry.outputValid
    simp only [Region.Contains,output,BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega,by omega⟩
  have n : s.regs.get? .x11 = some (BitVec.ofNat 64 (count s).toNat) := by simpa using entry.len
  obtain ⟨u,path,kept,_,_,returned,zero,cursor⟩ :=
    fill_call entry frame (pointer s) (count s).toNat (count s).isLt entry.starts entry.ptr n span
  rw [(Retires.unique run.1 path.erase run.2 returned).1]
  intro r valid h
  by_cases same : r = .PC
  · subst r
    rw [returned]
    rfl
  by_cases ten : r = .x10
  · subst r
    rw [cursor]
    rfl
  by_cases eleven : r = .x11
  · subst r
    rw [zero]
    rfl
  have fixed : WritableRegister r = false := by
    cases r <;> first | rfl | contradiction
  rw [kept.regs r fixed]
  exact h

end Discv5.RISCV64
