import Proofs.Discv5ShellReceiveMacOSX86SinglePoll

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def pollZero (u : Cpu) := step (instruction 142) u
def pollBranch (u : Cpu) := singlePollDispatch (pollZero u)

theorem poll_reset (u : Cpu) (live : u.ms = none) :
    let v := pollZero u
    v.rip = u.rip + 3 ∧ v.mem = u.mem ∧ v.regs = {u.regs with r13 := 0} ∧
      v.ms = none ∧ v.flags.df = u.flags.df := by
  rw [pollZero, show instruction 142 = ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ by decide +kernel]
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set,
    Value.writeView, Flags.logic, Flags.fromResult]
  rfl

theorem single_poll_segment {s u : Cpu}
    (live : u.ms = none) (pc : u.rip = s.rip + 727)
    (image : loaded u.mem s.rip linkedBody) (outside : ReturnOutside s)
    (error : canonical (s.rip + 866) = true) :
    ∃ trace, trace.length ≤ 3 ∧ (∀ o ∈ trace, o.read = none ∧ o.write = none) ∧ Segment s.rip (continuation s) u trace (singlePollDispatch u) := by
  let v := testRet u .d .rax 2
  have start : u.rip = pcAt s.rip 143 := pc
  have mid : v.rip = pcAt s.rip 144 := by
    change u.rip + 2#64 = s.rip + 729#64
    rw [pc, BitVec.add_assoc]; rfl
  have first := actual_step live (start ▸ outside _) image _ start
  have second := actual_step (s := v) live (mid ▸ outside _) image _ mid
  have retired : step (instruction 143) u = v := by
    rw [show instruction 143 = ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ by decide +kernel]
    exact test_retired _ _ _ _ live
  let w := step (instruction 144) v
  have run : singlePollDispatch u = if errorBit u then w else step (instruction 145) w := by
    have a : singlePollInstructions[0]! = instruction 143 := by decide +kernel
    have b : singlePollInstructions[1]! = instruction 144 := by decide +kernel
    have c : singlePollInstructions[2]! = instruction 145 := by decide +kernel
    simp only [singlePollDispatch, a, b, c, retired, w]
  rw [retired] at first
  rw [run]
  cases neg : errorBit u with
  | true =>
    rw [if_pos rfl]
    refine ⟨_, by simp, ?_, first.append second⟩
    intro o m
    simp only [List.mem_append,List.mem_singleton] at m
    rcases m with rfl|rfl <;> exact ⟨rfl,rfl⟩
  | false =>
    have missed : w = v.setRip (v.rip + 6#64) := by
      unfold w
      rw [show instruction 144 = ⟨.jcc .s 131, 6⟩ by decide +kernel,
        step_jcc (s := v) (len := 6) .s 131 live (by
          intro _
          change canonical (u.rip + 2#64 + 6#64 + 131) = true
          simpa only [pc, BitVec.add_assoc, BitVec.reduceAdd] using error)]
      rw [show Cc.s.eval v.flags = _ from result_sign u, neg]; rfl
    have next : w.rip = pcAt s.rip 145 := by
      rw [missed]
      change u.rip + 2#64 + 6#64 = s.rip + 735#64
      simp [pc, BitVec.add_assoc]
    have last := actual_step (s := w) (by rw [missed]; exact live) (next ▸ outside _)
      (by rw [missed]; exact image) _ next
    refine ⟨_, by simp, ?_, first.append (second.append last)⟩
    intro o m
    simp only [List.mem_append,List.mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem poll_branch_segment {s u : Cpu}
    (live : u.ms = none) (pc : u.rip = s.rip + 724)
    (image : loaded u.mem s.rip linkedBody) (outside : ReturnOutside s)
    (error : canonical (s.rip + 866) = true) (idle : canonical (s.rip + 874) = true) :
    let t := pollBranch u
    ∃ trace, trace.length ≤ 4 ∧ (∀ o ∈ trace, o.read = none ∧ o.write = none) ∧ Segment s.rip (continuation s) u trace t ∧
      t.rip = (if errorBit u then s.rip + 866 else if zeroResponse u then s.rip + 874 else s.rip + 741) ∧
      t.ms = none ∧ t.mem = u.mem ∧ t.regs = {u.regs with r13 := 0} ∧ t.flags.df = u.flags.df := by
  have start : u.rip = pcAt s.rip 142 := pc
  have first := actual_step live (start ▸ outside _) image _ start
  obtain ⟨rip, mem, regs, active, df⟩ := poll_reset u live
  have p : (pollZero u).rip = s.rip + 727 := by rw [rip, pc, BitVec.add_assoc]; rfl
  obtain ⟨trace, k, quiet, run⟩ := single_poll_segment active p (by rw [mem]; exact image) outside error
  have final := single_poll_dispatch _ active
    (by simpa only [p, BitVec.add_assoc, BitVec.reduceAdd] using error)
    (by simpa only [p, BitVec.add_assoc, BitVec.reduceAdd] using idle)
  refine ⟨_, ?_, ?_, first.append run, ?_⟩
  · rw [List.length_append, List.length_singleton]; omega
  · intro o m
    rcases List.mem_append.mp m with head|tail
    · obtain rfl := List.mem_singleton.mp head
      exact ⟨rfl,rfl⟩
    exact quiet o tail
  · rw [pollBranch, final]
    refine ⟨?_, active, mem, regs, df⟩
    change singlePollTarget (pollZero u) = _
    simp [singlePollTarget, p, errorBit, zeroResponse, regs, BitVec.add_assoc]

end Discv5.ShellReceive.MacOS.X86_64
