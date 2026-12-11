import Proofs.Discv5ShellReceiveARM64LinuxDispatchRun

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def endpointErrno (t : State) : State := (t.writeReg64 (.gpr 9) 97).advancePC

def endpointRoute (t : State) : Slot :=
  if t.readReg64 .x0 = 0 then 76 else 62

def afterEndpointRoute (s t : State) : State :=
  (endpointErrno t).setPC (pcAt s.pc (endpointRoute t))

theorem dispatch_endpoint {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 60) :
    ∃ trace, Replay s t trace [] (afterEndpointRoute s t) ∧
      trace.length = 2 ∧ Cursor s (afterEndpointRoute s t) (endpointRoute t) := by
  have mov : (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 9) 97 0) t = endpointErrno t := rfl
  have load := retire e start.frame start.position start.running (by decide +kernel) (by decide) mov
  have at61 : (endpointErrno t).pc = pcAt s.pc 61 := by
    change t.pc + 4#64 = _
    rw [start.position]
    exact pc_step (by decide)
  have jump : cbDest (endpointErrno t) false .x0 60 = pcAt s.pc (endpointRoute t) := by
    unfold endpointRoute cbDest
    change (if (t.readReg64 .x0 == 0#64) then (endpointErrno t).pc + 60 else _) = _
    rw [at61]
    by_cases zero : t.readReg64 .x0 = 0
    · rw [if_pos zero, beq_iff_eq.mpr (show t.readReg64 .x0 = 0#64 from zero)]
      simp only [if_true, pcAt, BitVec.add_assoc]
      rfl
    · rw [if_neg zero, beq_eq_false_iff_ne.mpr (show t.readReg64 .x0 ≠ 0#64 from zero)]
      simp only [Bool.false_eq_true, if_false]
      exact pc_step (by decide)
  obtain ⟨trace, path, len⟩ := compare_branch e (t := endpointErrno t)
    start.frame start.running at61 false .x0 60 (by decide +kernel) jump
  exact ⟨_, load.append path, by simp only [List.length_append, List.length_cons, List.length_nil, len],
    ⟨start.frame, start.saved, start.running, start.stack, start.contextAddr, start.deadlineAddr,
      start.eventAddr, rfl⟩⟩

end Discv5.ShellReceive.ARM64.Linux
