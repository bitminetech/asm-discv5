import Proofs.Discv5ShellReceiveARM64LinuxEndpointEntry

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def recvSaved (t : State) : State := (t.writeReg64 (.gpr 22) (t.readReg64 .x0)).advancePC
def endpointInput (t : State) : State :=
  ((recvSaved t).writeReg64 .x0 (t.sp + 64)).advancePC
def endpointOutput (t : State) : State :=
  ((endpointInput t).writeReg64 .x1 (t.readReg64 (.gpr 21) + 16)).advancePC
def atEndpoint (s t : State) : State :=
  ((endpointOutput t).writeReg64 .lr (endpointLink s.pc)).setPC (endpointBase s.pc)

theorem call_endpoint {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running)
    (position : t.pc = pcAt s.pc 56) :
    ∃ trace, Replay s t trace [] (atEndpoint s t) ∧ trace.length = 4 := by
  have p57 : (recvSaved t).pc = pcAt s.pc 57 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have p58 : (endpointInput t).pc = pcAt s.pc 58 := by
    change (recvSaved t).pc + 4#64 = _
    rw [p57]
    exact pc_step (by decide)
  have p59 : (endpointOutput t).pc = pcAt s.pc 59 := by
    change (endpointInput t).pc + 4#64 = _
    rw [p58]
    exact pc_step (by decide)
  have save : (userProgram s.pc).evalInst (.logicalShift .W64 .ORR (.gpr 22) .xzr .x0 .LSL 0) t =
      recvSaved t := Discv5.Action.ARM64.move_gpr s.pc t (.gpr 22) .x0
  have input : (userProgram s.pc).evalInst (.addSubImm .W64 .ADD .x0 .sp 64 false) (recvSaved t) =
      endpointInput t := Discv5.Bucket.ARM64.add_imm s.pc (recvSaved t) .x0 .sp 64
  have output : (userProgram s.pc).evalInst (.addSubImm .W64 .ADD .x1 (.gpr 21) 16 false) (endpointInput t) =
      endpointOutput t := Discv5.Bucket.ARM64.add_imm s.pc (endpointInput t) .x1 (.gpr 21) 16
  have branch : (userProgram s.pc).evalInst (.bl (-1084#64)) (endpointOutput t) = atEndpoint s t := by
    change ((endpointOutput t).writeReg64 .lr ((endpointOutput t).pc + 4)).setPC
      ((endpointOutput t).pc + (-1084#64)) = _
    rw [p59]
    change ((endpointOutput t).writeReg64 .lr (s.pc + 236#64 + 4#64)).setPC (s.pc + 236#64 + (-1084#64)) =
      ((endpointOutput t).writeReg64 .lr (s.pc + 240#64)).setPC (s.pc - 848#64)
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rw [show 236#64 + 4#64 = 240#64 from by decide +kernel,
        show 236#64 + (-1084#64) = -848#64 from by decide +kernel]
  have r56 := retire e stable (i := 56) position running (by decide +kernel) (by decide) save
  have r57 := retire e (u := recvSaved t) stable (i := 57) p57 running (by decide +kernel) (by decide) input
  have r58 := retire e (u := endpointInput t) stable (i := 58) p58 running (by decide +kernel) (by decide) output
  have r59 := retire e (u := endpointOutput t) stable (i := 59) p59 running (by decide +kernel) (by decide) branch
  exact ⟨_, ((r56.append r57).append r58).append r59, rfl⟩

theorem endpoint_run {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (stack : t.sp = localBase s)
    (eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base) (position : t.pc = pcAt s.pc 56) :
    ∃ (trace : List Observation) (u : State), Replay s t trace [] u ∧
      trace.length ≤ 30 ∧ Discv5.ShellEndpoint.ARM64.Preserved (atEndpoint s t) u ∧
      Discv5.ShellEndpoint.ARM64.Result .linux (atEndpoint s t) u ∧
      Discv5.ShellEndpoint.ARM64.Frame (atEndpoint s t) u ∧
      ∃ path, Discv5.ShellEndpoint.ARM64.Completed .linux (endpointBase s.pc) (endpointLink s.pc)
        (atEndpoint s t) path u := by
  let entry := atEndpoint s t
  have fromAddr : entry.readReg64 .x0 = localBase s + (64 : Address) := by
    change t.sp + 64#64 = _
    rw [stack]
    rfl
  have toAddr : entry.readReg64 .x1 = (eventStorage s).base + (16 : Address) := by
    change t.readReg64 (.gpr 21) + 16#64 = _
    rw [eventAddr]
    rfl
  have checked := endpoint_entry e (t := entry) stable running rfl stack rfl fromAddr toAddr
  obtain ⟨u, path, native, bound, _⟩ := ARM64.Linux.discv5_shell_endpoint.equal.termination entry checked
  obtain ⟨trace, branch, len⟩ := call_endpoint e stable running position
  have live : entry.pc ≠ continuation s := by
    intro atReturn
    apply e.returnOutside (endpointCode s) (by simp [executableRegions])
    rw [← atReturn]
    have first := Discv5.Bucket.ARM64.offset_in
      (e.regions (endpointCode s) (by simp [executableRegions])) (i := 0) (by change 0 < 136; decide)
    change (endpointCode s).Contains (endpointBase s.pc + 0#64) at first
    rwa [BitVec.add_zero] at first
  have done := Replay.endpoint (owner := s) (s := entry)
    rfl live rfl stack checked
    (by rw [fromAddr]; exact local_read_loan e stable (t := entry) (off := 64) (by decide))
    (by
      rw [toAddr]
      exact write_loan e stable (t := entry) (r := eventStorage s) (off := 16)
        (by simp [writableRegions]) (by change 48 ≤ eventCapacity; decide))
    native (.done u)
  refine ⟨_, u, branch.append done, ?_,
    ARM64.Linux.discv5_shell_endpoint.equal.abi _ _ _ checked native,
    ARM64.Linux.discv5_shell_endpoint.equal.reference _ _ _ checked native,
    (ARM64.Linux.discv5_shell_endpoint.equal.memorySafety _ _ _ checked native).2, path, native⟩
  simp only [List.length_append, List.length_map, List.length_nil, Nat.add_zero, len]
  omega

end Discv5.ShellReceive.ARM64.Linux
