import ImportedProofs.Secp256k1PointMul.RISCV64.Control
import Proofs.RISCV64.RegisterFrame

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance)
open Crypto.X25519.Invert.RISCV64 (Op execute)

private def roundDecrement : Op := scalarOp (.addi 19 19 (-1#64)) 2
private def roundContinue : Op := .core (.branchNonnegative 19 (-84#64))

set_option maxRecDepth 8192 in
private theorem counter_nonnegative (i : Fin 256) :
    decide (0 ≤ (BitVec.ofNat 64 i.val - 1#64).toInt) = decide (0 < i.val) :=
  (by decide +kernel : ∀ j : Fin 256,
    decide (0 ≤ (BitVec.ofNat 64 j.val - 1#64).toInt) = decide (0 < j.val)) i

theorem round_latch_effect {base : Addr} (s : CPU) (i : Fin 256)
    (pc : s.pc = base + 0xee#64) (counter : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    execute roundLatchCode s =
      { (s.put 19 (s.reg 19 - 1#64)) with pc := base + (if 0 < i.val then 0x9c#64 else 0xf4#64) } := by
  let next := (s.advance 2).put 19 (s.reg 19 - 1#64)
  have stepEq : roundDecrement.step s = next := by
    unfold next
    rw [BitVec.sub_eq_add_neg]
    rfl
  have nextReg : next.reg 19#5 = s.reg 19#5 - 1#64 := by
    simp (config := {decide := true}) [next, reg_put]
  have guard : (0 ≤ (next.reg 19#5).toInt) ↔ 0 < i.val := by
    rw [nextReg, counter]
    exact decide_eq_decide.mp (counter_nonnegative i)
  rw [show execute roundLatchCode s = roundContinue.step (roundDecrement.step s) by rfl, stepEq]
  change (if 0 ≤ (next.reg 19#5).toInt then {next with pc := next.pc + (-84#64)} else next.advance 4) = _
  simp only [guard]
  by_cases more : 0 < i.val <;> simp only [more, if_true, if_false]
  · unfold next
    change {(s.put 19 (s.reg 19 - 1#64)) with pc := s.pc + 2#64 + (-84#64)} = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · unfold next
    change {(s.put 19 (s.reg 19 - 1#64)) with pc := s.pc + 2#64 + 4#64} = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1PointMul.RISCV64
