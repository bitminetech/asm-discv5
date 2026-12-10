import Proofs.Discv5ShellClockX86_64MacosRandomImport

namespace Discv5.ShellClock.X86_64.Macos
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.MacOS (Grants)
open Discv5.Bucket.X86_64 (read_write_word)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def returned (api : Val) (random : RandomCompletion) (s t : Cpu) : Cpu :=
  random.finish (ready api s t)

theorem ready_return (api : Val) (s t : Cpu) :
    (ready api s t).mem.readSize .q (ready api s t).regs.rsp = s.rip + 49#64 := by
  change ((argLength s t).mem.writeSize .q ((argLength s t).regs.rsp - 8#64) (s.rip + 49#64)).readSize .q
    ((argLength s t).regs.rsp - 8#64) = _
  exact read_write_word _ _ _

theorem returned_facts (api : Val) (random : RandomCompletion) (s t : Cpu)
    (live : t.ms = none) (stack : t.regs.rsp = s.regs.rsp - 56#64)
    (saved : t.regs.rbx = output s) (status : t.regs.rbp = 8#64) :
    (returned api random s t).ms = none ∧
    (returned api random s t).rip = pcAt s.rip 16 ∧
    (returned api random s t).regs.rsp = s.regs.rsp - 56#64 ∧
    (returned api random s t).regs.rbx = output s ∧
    (returned api random s t).regs.rbp = 8#64 ∧
    (returned api random s t).regs.rax = random.status.zeroExtend 64 := by
  have rip : (returned api random s t).rip = s.rip + 49#64 := ready_return api s t
  have addr : s.rip + 49#64 = pcAt s.rip 16 := rfl
  refine ⟨?_, rip.trans addr, ?_, ?_, ?_, ?_⟩
  · simpa [returned, RandomCompletion.finish, ready, called, argLength, argPointer,
      stored, branched, tested, Cpu.setRip, Cpu.setReg, Cpu.push] using live
  · simp only [returned, RandomCompletion.finish, ready, called, Cpu.setRip, Cpu.push]
    simp [argLength, argPointer, stored, branched, tested, Cpu.setReg, Cpu.setRip,
      Regs.set, Regs.get, Value.writeView, stack]
    exact BitVec.sub_add_cancel _ _
  · simpa [returned, RandomCompletion.finish, ready, called, argLength, argPointer,
      stored, branched, tested, Cpu.setRip, Cpu.setReg, Cpu.push, Regs.set, Value.writeView] using saved
  · simpa [returned, RandomCompletion.finish, ready, called, argLength, argPointer,
      stored, branched, tested, Cpu.setRip, Cpu.setReg, Cpu.push, Regs.set, Value.writeView] using status
  · rfl

end Discv5.ShellClock.X86_64.Macos
