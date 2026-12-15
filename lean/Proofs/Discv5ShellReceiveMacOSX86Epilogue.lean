import Proofs.Discv5ShellReceiveMacOSX86ReturnRegs
namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less pop_effect immediate_add return_effect continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popLength popState pop_facts pop_register_effect popRegister)

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def releaseFrame : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 216), 7⟩

def epilogueState (u : Cpu) : Cpu := step releaseFrame (step clearStatus u)

theorem epilogue_setup (s u : Cpu) (pc : u.rip = pcAt s.rip ⟨179, by decide⟩)
    (sp : u.regs.rsp = s.regs.rsp - 264) (live : u.ms = none) :
    (step clearStatus u).rip = pcAt s.rip ⟨180, by decide⟩ ∧
      (step clearStatus u).mem = u.mem ∧ (step clearStatus u).ms = none ∧
      (epilogueState u).rip = pcAt s.rip ⟨181, by decide⟩ ∧
      (epilogueState u).regs.rsp = spillAddress s 6 ∧
      (epilogueState u).mem = u.mem ∧ (epilogueState u).ms = none ∧
      (epilogueState u).regs.rax = 0 := by
  have first : offset (179 : Slot) = 896 := by decide +kernel
  have second : offset (180 : Slot) = 898 := by decide +kernel
  have third : offset (181 : Slot) = 905 := by decide +kernel
  let t := step clearStatus u
  have cleared : t.rip = pcAt s.rip ⟨180, by decide⟩ ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp - 264 ∧ t.regs.rax = 0 := by
    simp [t, clearStatus, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get,
      Regs.set, Value.writeView, Value.trunc, pc, sp, pcAt, first, second, third, BitVec.add_assoc]
  obtain ⟨tp, tm, tl, ts, tz⟩ := cleared
  refine ⟨tp, tm, tl, ?_⟩
  change (step releaseFrame t).rip = _ ∧ (step releaseFrame t).regs.rsp = _ ∧
    (step releaseFrame t).mem = _ ∧ (step releaseFrame t).ms = _ ∧ (step releaseFrame t).regs.rax = _
  rw [show releaseFrame = ⟨.bin .add .q (.reg .rsp) (.imm 216), 7⟩ from rfl,
    immediate_add t .rsp 216 7 tl]
  simp [Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set, Value.writeView, tp,
    tm, tl, ts, tz, pcAt, first, second, third, spillAddress, BitVec.add_assoc, BitVec.sub_eq_add_neg]

theorem return_site : instruction ⟨187, by decide⟩ = ⟨.ret, 1⟩ := by decide +kernel

theorem final_return (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨181, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none)
    (returnWord : u.mem.readSize .q s.regs.rsp = continuation s)
    (canonicalReturn : canonical (continuation s) = true) :
    step (instruction ⟨187, by decide⟩) (popState u 6) = returned s u := by
  have state := pop_properties s u startPC startSP live 6 (by decide)
  have sp : (popState u 6).regs.rsp = s.regs.rsp := by
    simpa [spillAddress] using state.2.2.1
  have link : continuation (popState u 6) = continuation s := by
    change (popState u 6).mem.readSize .q (popState u 6).regs.rsp = _
    rw [state.2.1, sp, returnWord]
  have target : canonical (continuation (popState u 6)) = true := by rw [link]; exact canonicalReturn
  rw [return_site]
  rw [return_effect (popState u 6) state.1 target]
  unfold returned
  rw [sp, link]

end Discv5.ShellReceive.MacOS.X86_64
