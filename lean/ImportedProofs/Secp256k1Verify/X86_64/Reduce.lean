import ImportedProofs.Secp256k1Verify.X86_64.SignatureCompare
import ImportedProofs.Secp256k1Verify.X86_64.FlagReplay
import ImportedProofs.Secp256k1Verify.Spec
import Proofs.P256ModMul.ReduceWide

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect execute_append)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow)
open Crypto.P256.PointLoad.X86_64 (modulusWordsAt)
open Crypto.P256.ModMul (radix wideValue reduceWide reduceWide_value)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

def subtractOrder : List Instr :=
  [move .rax .r8, ⟨.bin .sub .q (.reg .rax) (.mem (fromReg .r15 0)), 3⟩,
   move .rdx .r9, ⟨.bin .sbb .q (.reg .rdx) (.mem (fromReg .r15 8)), 4⟩,
   move .rcx .r10, ⟨.bin .sbb .q (.reg .rcx) (.mem (fromReg .r15 16)), 4⟩,
   move .rsi .r11, ⟨.bin .sbb .q (.reg .rsi) (.mem (fromReg .r15 24)), 4⟩]

def selectReduced : List Instr :=
  [⟨.cmov .ae .q .r8 (.reg .rax), 4⟩, ⟨.cmov .ae .q .r9 (.reg .rdx), 4⟩,
   ⟨.cmov .ae .q .r10 (.reg .rcx), 4⟩, ⟨.cmov .ae .q .r11 (.reg .rsi), 4⟩]

def reduceOrder := subtractOrder ++ selectReduced

theorem reduction_sites :
    checkPath 0x13b subtractOrder = true ∧ checkFlagPath 0x156 selectReduced = true ∧
    checkPath 0x3fb subtractOrder = true ∧ checkFlagPath 0x416 selectReduced = true := by decide +kernel

def difference (s : Cpu) : Words := ⟨s.regs.get .rax, s.regs.get .rdx, s.regs.get .rcx, s.regs.get .rsi⟩

structure Subtracted (s t : Cpu) : Prop where
  value : difference t = (subLimbs (words s) (modulusWordsAt s)).1
  borrow : t.flags.cf = (subLimbs (words s) (modulusWordsAt s)).2
  source : words t = words s
  saved : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → r ≠ .rsi → t.regs.get r = s.regs.get r
  mem : t.mem = s.mem
  pc : t.rip = s.rip + 27#64
  live : t.ms = none

set_option linter.unusedSimpArgs false in
theorem subtract_effect (s : Cpu) (live : s.ms = none) : Subtracted s (execute subtractOrder s) := by
  constructor
  all_goals try intro r a b c d
  all_goals simp (config := {decide := true}) [subtractOrder, execute, move_effect, step_sub_operand, step_sbb_operand,
    sub_borrow, sbb_borrow, live, fromReg, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.trunc_q, Value.writeView_q, Regs.get_set_same,
    Regs.get_set_ne, words, difference, modulusWordsAt, subLimbs, BitVec.add_assoc, *]
  simp [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

structure Selected (s t : Cpu) : Prop where
  words : words t = if s.flags.cf then words s else difference s
  saved : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r
  mem : t.mem = s.mem
  pc : t.rip = s.rip + 16#64
  live : t.ms = none

set_option linter.unusedSimpArgs false in
theorem select_effect (s : Cpu) (live : s.ms = none) : Selected s (execute selectReduced s) := by
  cases carry : s.flags.cf <;> constructor
  all_goals try intro r a b c d
  all_goals simp (config := {decide := true}) [selectReduced, execute, words, difference, X86.step, Cpu.stopped,
    live, Op.lockIllegal, Operand.locked, Cc.eval, carry, Cpu.readOperand, Cpu.setReg, Cpu.setRip,
    Cpu.getReg, Value.writeView_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, *]
  all_goals simp [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

structure Reduced (s t : Cpu) : Prop where
  value : (words t).value = (words s).value % order
  saved : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → r ≠ .rsi →
    r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r
  mem : t.mem = s.mem
  pc : t.rip = s.rip + 43#64
  live : t.ms = none

theorem reduce_order_effect (s : Cpu) (live : s.ms = none) (modulus : (modulusWordsAt s).value = order) :
    Reduced s (execute reduceOrder s) := by
  rw [reduceOrder, execute_append]
  let mid := execute subtractOrder s
  have sub := subtract_effect s live
  have choose := select_effect mid sub.live
  refine ⟨?_, ?_, choose.mem.trans sub.mem, ?_, choose.live⟩
  · let a := words s
    let n := modulusWordsAt s
    have small : a.value < 2 * n.value := by
      have fits : a.value < radix := a.value_lt
      have half : radix ≤ 2 * order := by decide +kernel
      change n.value = order at modulus
      omega
    rw [choose.words, sub.borrow, sub.source, sub.value]
    have same : (if (subLimbs a n).2 then a else (subLimbs a n).1) = reduceWide a n 0#64 := by
      cases borrow : (subLimbs a n).2 <;> simp [reduceWide, borrow]
    change ((if (subLimbs a n).2 then a else (subLimbs a n).1) : Words).value = _
    rw [same, reduceWide_value _ _ _ (by simpa [wideValue] using small)]
    have exactOrder : n.value = order := modulus
    simp only [wideValue, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, exactOrder]
    change (if a.value < order then a.value else a.value - order) = a.value % order
    by_cases below : a.value < order
    · rw [if_pos below, Nat.mod_eq_of_lt below]
    · rw [if_neg below, Nat.mod_eq_sub_mod (by omega : order ≤ a.value)]
      rw [Nat.mod_eq_of_lt (by omega : a.value - order < order)]
  · intro r ax dx cx si lo midLow midHigh hi
    exact (choose.saved r lo midLow midHigh hi).trans (sub.saved r ax dx cx si)
  · rw [choose.pc, sub.pc, BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1Verify.X86_64
