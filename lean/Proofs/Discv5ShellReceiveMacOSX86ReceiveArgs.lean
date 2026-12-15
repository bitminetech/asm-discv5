import Proofs.Discv5ShellReceiveMacOSX86Timer

namespace Discv5.ShellReceive.MacOS.X86_64
open X86

def prepareDatagram : List Instr :=
  [⟨.mov .d (.mem (atStack 144)) (.imm 128), 11⟩,
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩,
   ⟨.lea .q .rsi {base := some .r12, disp := 56}, 5⟩,
   ⟨.mov .d (.reg .rdx) (.imm 1280), 5⟩,
   ⟨.mov .d (.reg .rcx) (.imm 128), 5⟩,
   ⟨.lea .q .r8 (atStack 16), 5⟩,
   ⟨.lea .q .r9 (atStack 144), 8⟩]

theorem receive_arguments_decode :
    ((linkedSites.drop 146).take 7).map Prod.snd = prepareDatagram := by decide +kernel

theorem receive_arguments (s : Cpu) (live : s.ms = none) :
    let memory := s.mem.writeSize .d (s.regs.rsp + 144) 128
    let out := prepareDatagram.foldl (fun t ins => step ins t) s
    out.rip = s.rip + 42 ∧ out.mem = memory ∧ out.ms = none ∧
      out.regs.rdi = memory.readSize .q s.regs.rbx ∧ out.regs.rsi = s.regs.r12 + 56 ∧
      out.regs.rdx = 1280 ∧ out.regs.rcx = 128 ∧ out.regs.r8 = s.regs.rsp + 16 ∧
      out.regs.r9 = s.regs.rsp + 144 ∧ out.regs.rsp = s.regs.rsp ∧
      out.regs.r12 = s.regs.r12 ∧ out.flags.df = s.flags.df := by
  simp only [prepareDatagram, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.writeMem, Value.writeView, wellFormed2, Operand.isMem, Regs.get, Regs.set,
    atStack, Ea.addr, Ea.offset, Value.trunc, Size.mask, BitVec.add_assoc, BitVec.reduceAdd]
  all_goals try rfl

end Discv5.ShellReceive.MacOS.X86_64
