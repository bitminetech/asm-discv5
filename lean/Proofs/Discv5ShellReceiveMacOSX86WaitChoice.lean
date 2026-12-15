import Proofs.Discv5ShellReceiveMacOSX86DecisionRun
import Proofs.Discv5ShellReceiveMacOSX86DatagramReplay

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive.MacOSWait (WaitPlan)

def NoTimer (mode : WaitPlan) := mode = .immediate ∨ mode = .infinite
def pollTimeout (mode : WaitPlan) : Val := if mode = .immediate then 0 else 0xffffffff

theorem clock_to_poll {s u : Cpu} {exports : String → Val} {c : ClockReply}
    (entry : Decision s exports c u) (outside : ReturnOutside s)
    (select : NoTimer (waitPlan s c)) (target : canonical (s.rip + 686) = true) :
    ∃ trace v, trace.length ≤ 2 ∧ Segment s.rip (continuation s) u trace v ∧ Context s exports v ∧
      v.rip = s.rip + 686 ∧ v.regs.rdx = pollTimeout (waitPlan s c) := by
  have pc := entry.next
  rcases select with now | forever
  · rw [now] at pc
    have pos : u.rip = pcAt s.rip 135 := pc
    have first := actual_step entry.live (pos ▸ outside _) entry.stable.image _ pos
    have op : instruction 135 = ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ := by decide +kernel
    have effect :
        let v := step (instruction 135) u
        v.regs = {u.regs with rdx := 0} ∧ v.mem = u.mem ∧ v.rip = u.rip + 2 ∧
        v.flags.df = u.flags.df ∧ v.ms = none := by
      simp [op, step, Cpu.stopped, entry.live, wellFormed2, Operand.isMem, Cpu.readOperand,
        Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set,
        Value.writeView, Flags.logic, Flags.fromResult]
      rfl
    obtain ⟨regs, memory, next, df, live⟩ := effect
    refine ⟨_, _, by simp, first, ⟨live, df.trans entry.forward, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [memory]; exact entry.stable
    · rw [regs]; exact entry.stack
    · rw [regs]; exact entry.socket
    · rw [regs]; exact entry.event
    · rw [regs, memory]; exact entry.descriptor
    · change u.rip = s.rip + 684 at pc
      rw [next, pc, BitVec.add_assoc]; rfl
    · rw [regs, now]; rfl
  · rw [forever] at pc
    have pos : u.rip = pcAt s.rip 133 := pc
    have first := actual_step entry.live (pos ▸ outside _) entry.stable.image _ pos
    let v := step (instruction 133) u
    have changeReg : v = {u with rip := u.rip + 5#64, regs := u.regs.set .rdx 0xffffffff} := by
      unfold v
      rw [show instruction 133 = ⟨.mov .d (.reg .rdx) (.imm 0xffffffff), 5⟩ by decide +kernel,
        argument_immediate32 _ _ _ _ entry.live]
      rfl
    have mid : v.rip = pcAt s.rip 134 := by
      rw [changeReg]
      change u.rip + 5#64 = s.rip + 682#64
      change u.rip = s.rip + 677#64 at pc
      rw [pc, BitVec.add_assoc]; rfl
    have saved : Context s exports v := by
      rw [changeReg]
      exact ⟨entry.live, entry.forward, entry.stable, entry.stack, entry.socket,
        entry.event, entry.descriptor⟩
    have last := actual_step saved.live (mid ▸ outside _) saved.stable.image _ mid
    have dest : v.rip + 2#64 + 2 = s.rip + 686 := by
      change v.rip = s.rip + 682#64 at mid
      simp [mid, BitVec.add_assoc]
    rw [show instruction 134 = ⟨.jmp (.rel 2), 2⟩ by decide +kernel,
      step_jmp_rel 2 saved.live (by rw [dest]; exact target), dest] at last
    refine ⟨_, _, ?_, first.append last, ⟨saved.live, saved.forward, saved.stable,
      saved.stack, saved.socket, saved.event, saved.descriptor⟩, rfl, ?_⟩
    · simp
    · change v.regs.rdx = _
      rw [changeReg, forever]; rfl

end Discv5.ShellReceive.MacOS.X86_64
