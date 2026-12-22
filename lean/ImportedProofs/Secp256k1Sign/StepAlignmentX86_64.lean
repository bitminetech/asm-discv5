import ImportedProofs.Secp256k1Sign.StepRemainingX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def maskTest : Instr := ⟨.bin .test .b (.reg .rdx) (.imm 7),3⟩

theorem mask_effect (s : Cpu) (live : s.ms = none) :
    let t := step maskTest s
    t.rip = s.rip+3 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ Cc.ne.eval t.flags = decide (s.regs.rdx &&& 7 ≠ 0) := by
  simp [maskTest,step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Regs.get,
    Value.trunc,Size.mask,wellFormed2,Operand.isMem,Operand.locked,Cpu.setFlags,
    Cpu.setRip,Cpu.undefBit,Flags.logic,Flags.fromResult,Cc.eval,Value.isZero,BitVec.and_assoc]
  apply Bool.eq_iff_iff.mpr
  simp

end Discv5.Step.X86_64
