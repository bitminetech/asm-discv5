import ImportedProofs.Secp256k1Sign.PathRISCV64

namespace Discv5.IDSign.RISCV64
open Discv5.Imported.Secp256k1Sign.Supplier
set_option maxHeartbeats 2500000
set_option maxRecDepth 40000

open Crypto.RISCV64 Crypto.RISCV64.SailPort

def loadFour : Instruction := ⟨.addi 5 0 4, 2⟩
def skipInvalid : Instruction := ⟨.branch .ne 10 5 6, 4⟩
def invalid : Instruction := ⟨.addi 10 0 2, 2⟩

def project (site : Discv5.LogDistance.RISCV64.Site) : Option Instruction :=
  (scalarOp site.instr).map fun op => ⟨op,site.encoding.width⟩

theorem status_decoded (layout : LinkLayout) :
    (((sites layout).drop 40).take 3).map project = [some loadFour,some skipInvalid,some invalid] := by
  cases layout <;> decide +kernel

def translate (s : CPU) : CPU :=
  let t := skipInvalid.step (loadFour.step s)
  if s.reg 10 = 4#64 then invalid.step t else t

theorem status_effect (s : CPU) :
    (translate s).reg 10 = remap (s.reg 10) ∧ (translate s).pc = s.pc + 8 ∧
    (translate s).mem = s.mem ∧ (translate s).reg 2 = s.reg 2 := by
  have five : (loadFour.step s).reg 5 = 4#64 := by
    simp [loadFour,Instruction.step,CPU.reg,CPU.advance,CPU.put]
  have ten : (loadFour.step s).reg 10 = s.reg 10 := by
    simp [loadFour,Instruction.step,CPU.reg,CPU.advance,CPU.put]
  have branch : skipInvalid.step (loadFour.step s) = if s.reg 10 = 4#64 then
      (loadFour.step s).advance 4 else (loadFour.step s).advance 6 := by
    generalize eq : loadFour.step s = u at five ten ⊢
    simp [skipInvalid,Instruction.step,Branch.taken]
    change u.reg 10#5 = s.reg 10#5 at ten
    change u.reg 5#5 = 4#64 at five
    rw [ten,five]
    rfl
  unfold translate
  rw [branch]
  by_cases h : s.reg 10 = 4#64 <;> simp only [remap,h,↓reduceIte] <;>
    simp [invalid,loadFour,Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

open Crypto.Secp256k1.Sign.RISCV64
open Discv5.Imported.Secp256k1Sign.Supplier.RISCV64 (Ready answer)

theorem translated_answer {base} {c : SailCall base} {x : Input}
    {env events out} (input : Ready c x) (run : c.Execution env events out) :
    (translate out).reg 10 = BitVec.ofNat 64 (status (reference x)) ∧
    Writes c.cpu.mem (translate out).mem
      (c.cpu.reg 12) (out.reg 10) (reference x) := by
  have h := answer (c := c) (x := x) (AtSigner.bound input) run
  have e := status_effect out
  rw [e.2.2.1]
  exact ⟨e.1.trans h.code,h⟩

end Discv5.IDSign.RISCV64
