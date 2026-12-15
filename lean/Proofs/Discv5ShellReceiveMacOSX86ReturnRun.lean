import Proofs.Discv5ShellReceiveMacOSX86Epilogue
import Proofs.Discv5ShellReceiveMacOSX86Access

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def ReturnOutside (s : Cpu) : Prop :=
  ∀ i : Slot, pcAt s.rip i ≠ continuation s

theorem pop_segment {s u : Cpu} (start : u.rip = pcAt s.rip 181)
    (sp : u.regs.rsp = spillAddress s 6) (live : u.ms = none)
    (image : loaded u.mem s.rip linkedBody) (outside : ReturnOutside s)
    (n : Nat) (bound : n ≤ 6) :
    ∃ trace, trace.length = n ∧ Segment s.rip (continuation s) u trace (popState u n) := by
  induction n with
  | zero => exact ⟨[], rfl, .done _⟩
  | succ n ih =>
    obtain ⟨front, len, run⟩ := ih (by omega)
    obtain ⟨active, memory, _, pc⟩ := pop_properties s u start sp live n (by omega)
    have loadedNow : loaded (popState u n).mem s.rip linkedBody := by rwa [memory]
    have away : (popState u n).rip ≠ continuation s := pc ▸ outside _
    have one := actual_step active away loadedNow _ pc
    rw [(pop_slot n (by omega)).1] at one
    refine ⟨_, ?_, run.append one⟩
    rw [List.length_append, len]; rfl

theorem restored_segment {s u : Cpu} (start : u.rip = pcAt s.rip 181)
    (sp : u.regs.rsp = spillAddress s 6) (live : u.ms = none)
    (image : loaded u.mem s.rip linkedBody) (outside : ReturnOutside s)
    (link : u.mem.readSize .q s.regs.rsp = continuation s)
    (valid : canonical (continuation s) = true) :
    ∃ trace, trace.length = 7 ∧ Segment s.rip (continuation s) u trace (returned s u) := by
  obtain ⟨front, len, run⟩ := pop_segment start sp live image outside 6 (by decide)
  obtain ⟨active, memory, _, pc⟩ := pop_properties s u start sp live 6 (by decide)
  have loadedNow : loaded (popState u 6).mem s.rip linkedBody := by rwa [memory]
  have away : (popState u 6).rip ≠ continuation s := pc ▸ outside _
  have one := actual_step active away loadedNow _ pc
  rw [final_return s u start sp live link valid] at one
  refine ⟨_, ?_, run.append one⟩
  rw [List.length_append, len]; rfl

theorem epilogue_segment {s u : Cpu} (pc : u.rip = pcAt s.rip 179)
    (sp : u.regs.rsp = s.regs.rsp - 264) (live : u.ms = none)
    (image : loaded u.mem s.rip linkedBody) (outside : ReturnOutside s)
    (link : u.mem.readSize .q s.regs.rsp = continuation s)
    (valid : canonical (continuation s) = true) :
    ∃ trace, trace.length = 9 ∧
      Segment s.rip (continuation s) u trace (returned s (epilogueState u)) := by
  obtain ⟨next, mem, running, start, stack, same, active, _⟩ := epilogue_setup s u pc sp live
  have first := actual_step live (pc ▸ outside 179) image 179 pc
  have middle : loaded (step clearStatus u).mem s.rip linkedBody := by rwa [mem]
  have second := actual_step running (next ▸ outside 180) middle 180 next
  rw [show instruction 179 = clearStatus by decide +kernel] at first
  rw [show instruction 180 = releaseFrame by decide +kernel] at second
  obtain ⟨tail, len, run⟩ := restored_segment start stack active (by rwa [same]) outside
    (by rwa [same]) valid
  refine ⟨_, ?_, first.append (second.append run)⟩
  rw [List.length_append, List.length_append, len]; rfl

end Discv5.ShellReceive.MacOS.X86_64
