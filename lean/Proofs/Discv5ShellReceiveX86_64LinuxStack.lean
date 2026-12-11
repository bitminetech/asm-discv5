import Proofs.Discv5BucketX86_64Execute
import Proofs.Discv5BucketX86_64Prologue
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spillRegister spills writeN_outside read_word_unchanged read_write_word pop_effect)

set_option linter.unusedSimpArgs false

theorem stack_byte_nat {s : Cpu} (room : 192 ≤ s.regs.rsp.toNat)
    {n i : Nat} (space : n ≤ 192) (fits : i < n) :
    (s.regs.rsp - BitVec.ofNat 64 n + BitVec.ofNat 64 i).toNat = s.regs.rsp.toNat - n + i := by
  have max := s.regs.rsp.isLt
  have off : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have byte : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have enough : BitVec.ofNat 64 n ≤ s.regs.rsp := by
    change (BitVec.ofNat 64 n).toNat ≤ s.regs.rsp.toNat
    omega
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le enough, off, byte, Nat.mod_eq_of_lt (by omega)]

theorem slots_separate {s : Cpu} (room : 192 ≤ s.regs.rsp.toNat)
    {x y i j : Nat} (xp : 0 < x) (yp : 0 < y) (xb : x ≤ 24) (yb : y ≤ 24)
    (distinct : x ≠ y) (first : i < 8) (second : j < 8) :
    spillAddress s x + BitVec.ofNat 64 i ≠ spillAddress s y + BitVec.ofNat 64 j := by
  intro h
  have eq := congrArg BitVec.toNat h
  change (s.regs.rsp - BitVec.ofNat 64 (8*x) + BitVec.ofNat 64 i).toNat =
    (s.regs.rsp - BitVec.ofNat 64 (8*y) + BitVec.ofNat 64 j).toNat at eq
  rw [stack_byte_nat room (by omega) (by omega), stack_byte_nat room (by omega) (by omega)] at eq
  omega

theorem saved_word {s : Cpu} (room : 192 ≤ s.regs.rsp.toNat) (n : Nat) (fit : n ≤ 6)
    {i : Nat} (used : i < n) :
    (spills s n).readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases newest : i = n
    · subst i
      exact read_write_word _ _ _
    · calc
        _ = (spills s n).readSize .q (spillAddress s (i+1)) := by
          apply read_word_unchanged
          intro j hj
          exact writeN_outside _ _ _ _ _ (fun q hq => slots_separate room
            (by omega) (by omega) (by omega) (by omega) (by omega) hj hq)
        _ = _ := ih (by omega) (by omega)

def popRegister (n : Nat) : GPR := spillRegister (5 - n)
def popLength (n : Nat) : Nat := if n < 4 then 2 else 1
def popInstruction (n : Nat) : Instr := ⟨.pop .q (.reg (popRegister n)), popLength n⟩
theorem pop_facts (u : Cpu) (n : Nat) (fit : n < 6) (live : u.ms = none) :
    let v := step (popInstruction n) u
    v.ms = none ∧ v.mem = u.mem ∧ v.regs.rsp = u.regs.rsp + 8#64 ∧
      v.rip = u.rip + BitVec.ofNat 64 (popLength n) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [popInstruction, popRegister, popLength, spillRegister, pop_effect, live,
      Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]

theorem pop_register_effect (u : Cpu) (n k : Nat) (nf : n < 6) (kf : k < 6) (live : u.ms = none) :
    (step (popInstruction n) u).regs.get (spillRegister k) =
      if k = 5 - n then u.mem.readSize .q u.regs.rsp else u.regs.get (spillRegister k) := by
  have ns : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases ns with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ks with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [popInstruction, popRegister, popLength, spillRegister, pop_effect, live,
      Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView]

def popState (u : Cpu) : Nat → Cpu
  | 0 => u
  | n + 1 => step (popInstruction n) (popState u n)
end Discv5.ShellReceive.X86_64.Linux
