import Proofs.Discv5ShellSendX86_64MacOSABI
import Models.Discv5ShellSendX86_64MacOSNative

namespace Discv5.ShellSend.X86_64.MacOS

open X86

def argumentSetup (s : Cpu) : Cpu :=
  let instructions : List WrapperSite := [⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩,
    ⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩]
  (instructions.map siteInstr).foldl (fun state insn => step insn state) s

theorem argumentSetup_effect (s : Cpu) (live : s.ms = none) :
    let t := argumentSetup s
    arguments t = ⟨(s.mem.readSize .q s.regs.rbx).truncate 32, s.regs.rbp + 56,
      s.mem.readSize .q (s.regs.rbp + 48), 0, s.regs.rsp, s.regs.rax.truncate 32⟩ ∧
    t.rip = s.rip + 19 ∧ t.mem = s.mem ∧ t.ms = none ∧ t.regs.r12 = s.regs.r12 := by
  unfold argumentSetup
  have ops : ([⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩,
      ⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩] : List WrapperSite).map siteInstr =
      [⟨.mov .d (.reg .r9) (.reg .rax), 3⟩,
        ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩,
        ⟨.lea .q .rsi {base := some .rbp, disp := 56}, 4⟩,
        ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 48}), 4⟩,
        ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩,
        ⟨.mov .q (.reg .r8) (.reg .rsp), 3⟩] := by decide +kernel
  dsimp only
  rw [ops]
  simp [List.foldl_cons, List.foldl_nil, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.undefBit, Oracle.draw, Ea.addr, Ea.offset, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, arguments, BitVec.add_assoc]
  simp only [show 18446744073709551615#64 = BitVec.allOnes 64 by decide +kernel,
    show 4294967295#32 = BitVec.allOnes 32 by decide +kernel, BitVec.and_allOnes, and_self]

end Discv5.ShellSend.X86_64.MacOS
