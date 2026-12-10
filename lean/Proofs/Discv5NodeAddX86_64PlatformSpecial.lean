import Proofs.Discv5NodeAddX86_64Platform

namespace Discv5.NodeAdd.X86_64
open X86
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem ordinary_platform (s : Cpu) (i : Instr) (ordinary : platformOrdinary i.op = true) :
    platformState (step i s) = platformState s := by
  obtain ⟨a,b,c,d,e,f,g⟩ := step_platform s i ordinary
  simp [platformState,a,b,c,d,e,f,g]

theorem bitScan_platform (s : Cpu) (dst src : GPR) (n : Nat) :
    platformState (step ⟨.bitcnt .bsr .q dst (.reg src),n⟩ s) = platformState s := by
  simp only [step, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
    Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
    Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or, bitScanStep, platformState]
  repeat' first | rfl | split

theorem copy_platform (s : Cpu) (live : s.ms = none) (clear : s.flags.df = false) :
    platformState (step Discv5.Copy.X86_64.copyBytes s) = platformState s := by
  by_cases zero : s.regs.rcx = 0#64
  · rw [Discv5.Copy.X86_64.iterationExit _ live zero]; rfl
  · rw [Discv5.Copy.X86_64.iteration _ live clear zero]; rfl

theorem zero_platform (s : Cpu) (live : s.ms = none) (clear : s.flags.df = false) :
    platformState (step Discv5.Zero.X86_64.zeroBytes s) = platformState s := by
  by_cases zero : s.regs.rcx = 0#64
  · rw [Discv5.Zero.X86_64.iterationExit _ live zero]; rfl
  · have appliesStore : repApplies .rep .stos = true := by decide
    simp [Discv5.Zero.X86_64.zeroBytes, step, Cpu.stopped, live, Op.lockIllegal,
      appliesStore, RepPrefix.terminates, Regs.get, Regs.set, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
      stringIter, Value.writeView, Value.trunc, Size.mask, Size.bytes, Mem.writeSize, Mem.writeN,
      clear, zero, platformState]

end Discv5.NodeAdd.X86_64
