import Proofs.Discv5ActionARM64Scalar
import Proofs.Discv5ShellOpenARM64LinuxSocket

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Exchange}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

abbrev record (s : State) (ep : UDPEndpoint) (c : Exchange) (op : Operation) :=
  receipt generic (scratch s) ep (allocated c.replies) c op

theorem Path.trap (op : Operation) (p : Path s c t u v (trapSlot op) n effects)
    (e : Entry ep s) (j : Slot) (unchanged : op ≠ .name)
    (args : arguments u op = request generic (scratch s) ep (allocated c.replies) op)
    (adjacent : (trapSlot op).val * 4 + 4 = j.val * 4)
    (loan : TrapLoan s u op := by trivial) :
    Path s c t ((u.writeReg64 .x0 (returned c.replies op)).advancePC)
      v j (n+1) (effects ++ [record s ep c op]) := by
  have fetch := fetches e p.work.frame p.pc p.work.running
    ((syscall_sites _).mpr (by cases op <;> decide))
  have step := Guided.trap (c := c) op fetch (caller_live e p.pc) loan (.done _)
  have ret : resume c op u = (u.writeReg64 .x0 (returned c.replies op)).advancePC := by
    cases op <;> first | rfl | contradiction
  have log : observed c u op = record s ep c op := by
    unfold observed record receipt
    rw [args]
  rw [ret, log] at step
  obtain ⟨tr, prior, bound⟩ := p.run
  exact ⟨p.work.same rfl p.work.running rfl rfl rfl rfl,
    by change u.pc + 4#64 = _; rw [p.pc]; exact pc_step adjacent,
    _, prior.append step, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩

def resultView (ep : UDPEndpoint) (out : Output) : Surface
  | .fd => out.context.slot
  | .tag => (family ep).toBitVec
  | .size => out.size
  | .kind => out.kind
  | .error => out.error
  | .port => out.endpoint.port
  | .family => out.endpoint.family
  | .low => out.endpoint.low
  | .high => out.endpoint.high

def Complete (ep : UDPEndpoint) (s : State) (c : Exchange) (out : Output)
    (effects : List Receipt) (bound : Nat) : Prop :=
  ∃ t trace, (Guided s c s trace effects t ∧ t.pc = continuation s) ∧ trace.length ≤ bound ∧ ReturnedABI s t ∧
    Frame s t ∧ inspect s t = resultView ep out ∧
    (∀ j : Nat, 16 ≤ j → j < 64 → t.mem.cells ((context s).base + BitVec.ofNat 64 j) =
      s.mem.cells ((context s).base + BitVec.ofNat 64 j))

theorem finish (e : Entry ep s) {out : Output} (p : Path s c s u (resultView ep out) 79 n effects)
    {bound : Nat} (fit : n + 6 ≤ bound) : Complete ep s c out effects bound := by
  obtain ⟨trace, steps, len⟩ := p.run
  obtain ⟨last, done, size⟩ := epilogue (native := c) e p.work.frame p.work.running p.work.stack p.pc
    (abi_at_return p.work.saved p.work.stack p.work.running).resumed
  have abi := abi_at_return p.work.saved p.work.stack p.work.running
  have replay := steps.append done
  rw [List.append_nil] at replay
  exact ⟨_, _, ⟨replay, abi.resumed⟩, by rw [List.length_append]; omega, abi,
    frame_same_memory rfl p.work.frame, p.work.surface, p.work.tail⟩

theorem report (e : Entry ep s) (p : Path s c s u (initial ep) 78 n effects) (err : Address)
    (code : u.readReg64 (.gpr 23) = err) {bound : Nat} (fit : n + 7 ≤ bound) :
    Complete ep s c (failure err).output effects bound := by
  have a := p.store e 79 .error err (.gpr 23) 21 16 (by decide +kernel) code
    (by rw [p.work.eventAddr]; rfl) (by decide)
  have view : put (initial ep) .error err = resultView ep (failure err).output := by
    funext cell; cases cell <;> rfl
  rw [view] at a
  exact finish e a fit

theorem Path.negateError (p : Path s c t u v i n effects) (e : Entry ep s) (j : Slot)
    (err : Address) (code : u.readReg64 .x0 = -err)
    (encoding : decoded i = some (.addSubShift .W64 .SUB (.gpr 23) .xzr .x0 .LSL 0))
    (adjacent : i.val * 4 + 4 = j.val * 4) :
    Path s c t (u.writeReg64 (.gpr 23) err).advancePC v j (n+1) effects := by
  have step : (userProgram s.pc).evalInst (.addSubShift .W64 .SUB (.gpr 23) .xzr .x0 .LSL 0) u =
      (u.writeReg64 (.gpr 23) err).advancePC := by
    have sub := Discv5.Action.ARM64.sub_gpr s.pc u (.gpr 23) .xzr .x0
    change (userProgram s.pc).evalInst (.addSubShift .W64 .SUB (.gpr 23) .xzr .x0 .LSL 0) u =
      (u.writeReg64 (.gpr 23) (0#64 - u.readReg64 .x0)).advancePC at sub
    rw [code, BitVec.zero_sub, BitVec.neg_neg] at sub
    exact sub
  exact p.next e j _ encoding (by decide) step rfl rfl rfl rfl rfl rfl rfl adjacent

theorem cleanup (e : Entry ep s) (p : Path s c s u (initial ep) 72 n effects)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd)
    (err : Address) (code : u.readReg64 .x0 = -err)
    {bound : Nat} (fit : n + 12 ≤ bound) :
    Complete ep s c (failure err).output (effects ++ [record s ep c .close]) bound := by
  have d := p.negateError e 73 err code (by decide +kernel) (by decide)
  have a73 := d.next (z := (d.state.writeReg64 .x0 (d.state.readReg64 (.gpr 22))).advancePC)
    e 74 (.logicalShift .W64 .ORR .x0 .xzr (.gpr 22) .LSL 0) (by decide +kernel) (by decide)
    (moved s.pc d.state .x0 (.gpr 22)) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a74 := a73.next (z := (a73.state.writeReg64 (.gpr 8) 57).advancePC)
    e 75 (.moveWide .W64 .MOVZ (.gpr 8) 57 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have call := Path.trap .close a74 e 76 (by decide)
    (by change Call.close 57 (u.readReg64 (.gpr 22)) = _; rw [fd]; rfl) (by decide)
  have next := call.jump e 78 8 (by decide +kernel) (by decide)
  exact report e next err rfl fit

end Discv5.ShellOpen.ARM64.Linux
