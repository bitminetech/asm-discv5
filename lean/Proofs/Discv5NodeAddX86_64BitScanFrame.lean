import Proofs.Discv5NodeAddX86_64ReferenceProgress
namespace Discv5.NodeAdd.X86_64
open X86
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem bitScan_memory (s : Cpu) (a : Val) (r src : GPR) (n : Nat) :
    (step ⟨.bitcnt .bsr .q r (.reg src), n⟩ s).mem.read a = s.mem.read a := by
  simp only [step, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
    Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
    Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or, bitScanStep]
  repeat' first | rfl | split
end Discv5.NodeAdd.X86_64
