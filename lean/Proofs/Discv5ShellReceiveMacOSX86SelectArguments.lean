import Proofs.Discv5ShellReceiveMacOSX86Timer
import X86.Theorems

namespace Discv5.ShellReceive.MacOS.X86_64
open X86

def prepareSelect : List Instr :=
  [⟨.lea .d .rdi {base := some .r15, disp := 1}, 4⟩,
   ⟨.mov .q (.reg .rsi) (.mem (atStack 208)), 8⟩,
   ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩,
   ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩,
   ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩]

theorem select_arguments_decode :
    ((linkedSites.drop 97).take 5).map Prod.snd = prepareSelect := by decide +kernel

theorem select_arguments (s : Cpu) (live : s.ms = none) :
    let out := prepareSelect.foldl (fun t ins => step ins t) s
    out.rip = s.rip + 19 ∧ out.mem = s.mem ∧
      out.regs.rdi = Value.trunc .d (s.regs.r15 + 1) ∧
      out.regs.rsi = s.mem.readSize .q (s.regs.rsp + 208) ∧
      out.regs.rdx = 0 ∧ out.regs.rcx = 0 ∧ out.regs.r8 = 0 := by
  simp only [prepareSelect, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.undefBit, Value.writeView,
    wellFormed2, Operand.isMem, Regs.get, Regs.set, atStack, Ea.addr, Ea.offset,
    Value.trunc, BitVec.add_assoc, BitVec.xor_self]

end Discv5.ShellReceive.MacOS.X86_64
