import ImportedProofs.Secp256k1Verify.RISCV64.RangeGrants
import ImportedProofs.Secp256k1Verify.Spec
import Proofs.P256ModMul.ReduceWide

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Poly1305 (Word)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord single_borrow sub_lo repeated_sub borrow_after_sub)
open Crypto.P256.ModMul (radix wideValue reduceWide reduceWide_value)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

private def lessWord (d a b : Reg) : Op := .core (.core (.sltu d a b))
private def sub (d a b : Reg) : Op := .core (.core (.core (.core (.sub d a b))))

private def subtractFirst : List Op :=
  [scalar (.load .double 30 25 0) 4, lessWord 29 14 30, sub 5 14 30]

private def subtractNext (dst src : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 30 25 off) 4, lessWord 31 src 30, sub dst src 30,
    lessWord 30 dst 29, sub dst dst 29, scalar (.or 29 31 30) 4]

def subtractOrder : List Op :=
  subtractFirst ++ subtractNext 6 15 8 ++ subtractNext 7 16 16 ++ subtractNext 28 17 24

private def selectWord (acc diff : Reg) : List Op :=
  [scalar (.xor 30 diff acc) 4, scalar (.and 30 30 29) 4, scalar (.xor acc acc 30) 4]

def selectReduced : List Op :=
  scalar (.addi 29 29 (-1)) 2 ::
    (selectWord 14 5 ++ selectWord 15 6 ++ selectWord 16 7 ++ selectWord 17 28)

def reduceOrder := subtractOrder ++ selectReduced

theorem reduction_sites :
    checkFragment (images 0) .verify 0x4a6 reduceOrder = true ∧
    checkFragment (images 0) .verify 0x65a reduceOrder = true := by decide +kernel

set_option linter.unusedSimpArgs false in
theorem reduce_reads (s : CPU) : dataEvents reduceOrder s = boundReads (s.reg 25) := by
  simp (config := {decide := true}) [reduceOrder, subtractOrder, subtractFirst, subtractNext,
    lessWord, sub, selectReduced, selectWord, dataEvents, boundReads,
    scalar, Op.step, Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.load]

private def difference (s : CPU) : Words := ⟨s.reg 5, s.reg 6, s.reg 7, s.reg 28⟩

structure Subtracted (s t : CPU) : Prop where
  value : difference t = (subLimbs (comparisonWords s) (modulusWordsAt s)).1
  borrow : t.reg 29 = flagWord (subLimbs (comparisonWords s) (modulusWordsAt s)).2
  source : comparisonWords t = comparisonWords s
  stack : t.reg 2 = s.reg 2
  result : t.reg 21 = s.reg 21
  output : t.reg 20 = s.reg 20
  orderPtr : t.reg 25 = s.reg 25
  mem : t.mem = s.mem
  pc : t.pc = s.pc + 84#64

set_option linter.unusedSimpArgs false in
theorem subtract_effect (s : CPU) : Subtracted s (run subtractOrder s) := by
  constructor <;>
    simp (config := {decide := true}) [subtractOrder, subtractFirst, subtractNext, lessWord, sub, run, scalar,
      Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Width.load, comparisonWords, difference, modulusWordsAt, subLimbs, BitVec.add_assoc,
      -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  all_goals simp only [single_borrow, sub_lo, borrow_after_sub, repeated_sub]
  all_goals trivial

private theorem mask_choice (a b : Word) (keep : Bool) :
    a ^^^ ((b ^^^ a) &&& (flagWord keep + (-1 : Word))) = if keep then a else b := by
  cases keep
  · have mask : flagWord false + (-1 : Word) = BitVec.allOnes 64 := by decide +kernel
    rw [mask, BitVec.and_allOnes, BitVec.xor_comm b a, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rfl
  · have mask : flagWord true + (-1 : Word) = 0#64 := by decide +kernel
    rw [mask, BitVec.and_zero, BitVec.xor_zero]
    rfl

structure Selected (keep : Bool) (s t : CPU) : Prop where
  value : comparisonWords t = if keep then comparisonWords s else difference s
  stack : t.reg 2 = s.reg 2
  result : t.reg 21 = s.reg 21
  output : t.reg 20 = s.reg 20
  orderPtr : t.reg 25 = s.reg 25
  mem : t.mem = s.mem
  pc : t.pc = s.pc + 50#64

set_option linter.unusedSimpArgs false in
theorem select_effect (s : CPU) (keep : Bool) (flag : s.reg 29 = flagWord keep) :
    Selected keep s (run selectReduced s) := by
  constructor <;>
    simp (config := {decide := true}) only [selectReduced, selectWord, run, scalar, Op.step,
      List.foldl_cons, List.foldl_nil, List.cons_append, List.nil_append,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put,
      Crypto.RISCV64.pc_advance, Crypto.RISCV64.pc_put, comparisonWords, difference, flag, mask_choice,
      Bool.false_eq_true, if_false, if_true, BitVec.add_assoc]
  all_goals cases keep <;> rfl

structure Reduced (s t : CPU) : Prop where
  value : (comparisonWords t).value = (comparisonWords s).value % order
  stack : t.reg 2 = s.reg 2
  result : t.reg 21 = s.reg 21
  output : t.reg 20 = s.reg 20
  orderPtr : t.reg 25 = s.reg 25
  mem : t.mem = s.mem
  pc : t.pc = s.pc + 134#64

theorem reduce_order_effect (s : CPU) (modulus : (modulusWordsAt s).value = order) :
    Reduced s (run reduceOrder s) := by
  rw [reduceOrder, show run (subtractOrder ++ selectReduced) s =
    run selectReduced (run subtractOrder s) from List.foldl_append]
  let mid := run subtractOrder s
  have sub := subtract_effect s
  have pick := select_effect mid _ sub.borrow
  refine ⟨?_, pick.stack.trans sub.stack, pick.result.trans sub.result, pick.output.trans sub.output,
    pick.orderPtr.trans sub.orderPtr, pick.mem.trans sub.mem, ?_⟩
  · let a := comparisonWords s
    let n := modulusWordsAt s
    have small : a.value < 2 * n.value := by
      have fits : a.value < radix := a.value_lt
      have half : radix ≤ 2 * order := by decide +kernel
      change n.value = order at modulus
      omega
    rw [pick.value, sub.source, sub.value]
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
  · rw [pick.pc, sub.pc, BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1Verify.RISCV64
