import Proofs.Discv5ShellSendX86_64WindowsABI
import Models.Discv5ShellSendX86_64WindowsNative

namespace Discv5.ShellSend.X86_64.Windows

open X86

def argumentSetup (s : Cpu) : Cpu :=
  let instructions : List WrapperSite := [⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩,
    ⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩, ⟨29, by decide⟩]
  (instructions.map siteInstr).foldl (fun state insn => step insn state) s

theorem argumentSetup_effect (s : Cpu) (live : s.ms = none) :
    let t := argumentSetup s
    let m := (s.mem.writeSize .q (s.regs.rsp + 40) s.regs.rax).writeSize .q
      (s.regs.rsp + 32) (s.regs.rsp + 48)
    t.regs.rcx = m.readSize .q s.regs.rbx ∧ t.regs.rdx = s.regs.rbp + 56 ∧
    t.regs.r8.truncate 32 = (m.readSize .d (s.regs.rbp + 48)).truncate 32 ∧
    t.regs.r9 = 0 ∧ t.regs.rsp = s.regs.rsp ∧
    t.rip = s.rip + 29 ∧ t.mem = m ∧ t.ms = none ∧ t.regs.r12 = s.regs.r12 := by
  unfold argumentSetup
  have ops : ([⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩,
      ⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩, ⟨29, by decide⟩] : List WrapperSite).map siteInstr =
      [⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩,
        ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩,
        ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩,
        ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx}), 3⟩,
        ⟨.lea .q .rdx {base := some .rbp, disp := 56}, 4⟩,
        ⟨.mov .d (.reg .r8) (.mem {base := some .rbp, disp := 48}), 4⟩,
        ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩] := by decide +kernel
  dsimp only
  rw [ops]
  simp [List.foldl_cons, List.foldl_nil, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.undefBit, Oracle.draw, Ea.addr, Ea.offset, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, Cpu.writeMem, BitVec.add_assoc]
  simp only [show 18446744073709551615#64 = BitVec.allOnes 64 by decide +kernel,
    show 4294967295#32 = BitVec.allOnes 32 by decide +kernel, BitVec.and_allOnes, and_self]

end Discv5.ShellSend.X86_64.Windows
