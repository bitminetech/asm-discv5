import Proofs.Discv5ShellNowX86_64LinuxPublic

namespace Discv5.ShellNow.X86_64.Linux

open X86 Discv5.Baseline

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def quiet (base : Val) (i : Slot) : Observation := ⟨pcAt base i, width i, none, none, []⟩
def readEvent (base address : Val) (i : Slot) : Observation := ⟨pcAt base i, width i, some (address, 8), none, []⟩
def callEvent (base sp : Val) (c : ClockCompletion) : Observation :=
  ⟨pcAt base 4, 2, none, some ⟨228, 1, (timespec sp).base⟩,
    c.writeOffsets.map (fun i => (timespec sp).base + BitVec.ofNat 64 i.val)⟩

def route (c : ClockCompletion) (base sp : Val) : List Observation :=
  [quiet base 0, quiet base 1, quiet base 2, quiet base 3, callEvent base sp c,
   quiet base 5, quiet base 6, quiet base 7, quiet base 8] ++
  (match c with
   | .sample .. => [readEvent base (timespec sp).base 9, readEvent base ((timespec sp).base+8) 10,
       quiet base 11, quiet base 12, quiet base 13, quiet base 14]
   | .error .. => []) ++ [quiet base 15, readEvent base sp 16]

theorem sample_pointers {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    (branched (.sample sample saved) s).regs.rsp = (timespec s.regs.rsp).base ∧
    (multiplied sample saved s).regs.rsp = (timespec s.regs.rsp).base ∧
    (loaded sample saved s).regs.rsp = (timespec s.regs.rsp).base := by
  have branch := sample_branch entry sample saved
  simp [loaded, multiplied, step, wellFormed2, Operand.isMem, Cpu.stopped,
    branch, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, Ea.addr, Ea.offset]

theorem trace_shape {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    programTrace c s = route c s.rip s.regs.rsp := by
  have prep := preparation_state s entry.live
  have arguments := ready_arguments s entry.live
  have status := status_state s entry.live c
  have start : (pushed s).rip = pcAt s.rip 1 := by simp [pushed, Cpu.setRip, pcAt, offset, offsets]
  cases c with
  | sample sample saved =>
    have branch := sample_branch entry sample saved
    have ptr := sample_pointers entry sample saved
    have before := before_division entry sample saved
    have after := after_division entry sample saved
    have sum := after_addition entry sample saved
    have finish := success_restored entry sample saved
    simp [programTrace, successTrace, route, quiet, readEvent, callEvent, userEvent, clockEvent,
      start, prep, arguments, status, branch, ptr, before, after, sum, finish, pcAt, offset, offsets, width, lengths]
  | error errno positive bounded writes saved =>
    have branch := error_branch entry (.error errno positive bounded writes saved)
      (errorNonzero errno positive bounded)
    have finish := restored_error entry (.error errno positive bounded writes saved)
      (errorNonzero errno positive bounded)
    simp [programTrace, errorTrace, route, quiet, readEvent, callEvent, userEvent, clockEvent,
      start, prep, arguments, status, branch, finish, pcAt, offset, offsets, width, lengths]

theorem route_public {s t : Cpu} {c d : ClockCompletion} (same : PublicEq s t c d) :
    route c s.rip s.regs.rsp = route d t.rip t.regs.rsp := by
  rw [same.base, same.stack]
  have operands := same.operands
  have offsets := same.offsets
  cases c with
  | sample x sx =>
    cases d with
    | sample y sy => rfl
    | error n p bound writes saved => simp [publicOperands, ClockCompletion.reply] at operands
  | error n p bound writes saved =>
    cases d with
    | sample y sy => simp [publicOperands, ClockCompletion.reply] at operands
    | error m q limit other scratch =>
      simp only [route, callEvent, offsets]

theorem publicTrace_proof : requirements.publicTrace := by
  intro left right c d a b af bf ta tb ea eb pub ca cb
  have va := run ea c
  have vb := run eb d
  obtain ⟨_, leftTrace⟩ := ca.1.unique va.1 ca.2 va.2
  obtain ⟨_, rightTrace⟩ := cb.1.unique vb.1 cb.2 vb.2
  rw [leftTrace, rightTrace, trace_shape ea c, trace_shape eb d]
  exact route_public pub

theorem timing_proof : requirements.timing := by
  intro cost mul div left right c d a b af bf ta tb ea eb pub ca cb
  have trace := publicTrace_proof left right c d a b af bf ta tb ea eb pub ca cb
  simp only [modeledCost, trace, pub.operands]

end Discv5.ShellNow.X86_64.Linux
