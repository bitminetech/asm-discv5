import Proofs.Discv5ShellOpenARM64MacOSName

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellClose.Windows (ResourceState)

def throughName (s : State) (ep : UDPEndpoint) (c : Environment) :=
  throughBind s ep c ++ [record s ep c .name]

open Discv5.ShellOpen.Linux (allocated)

theorem readName (e : Entry ep s) (bound : Bound ep s c) :
    ∃ z, Path s c s z (initial ep) 60 149 (throughName s ep c) ∧
      z.readReg64 (.gpr 22) = (allocated c.replies).fd ∧
      TLS z ∧ z.readReg32 .x0 = (returned c.toExchange .name).truncate 32 ∧
      z.mem.read32 host.tls = errno c.toExchange .name ∧ NameMemory s z c := by
  obtain ⟨u, p, fd, tls⟩ := bound.2.2
  have a58 := p.next (z := (p.state.writeReg64 (.gpr 9) 128).advancePC)
    e 55 (.moveWide .W32 .MOVZ (.gpr 9) 128 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have len := a58.store32 e 56 192 (.gpr 9) 128 (by decide) (by decide) (by decide +kernel)
    rfl (by decide)
  have a60 := len.next (z := (len.state.writeReg64 .x0 ((len.state.readReg32 (.gpr 22)).zeroExtend 64)).advancePC)
    e 57 (.logicalShift .W32 .ORR .x0 .xzr (.gpr 22) .LSL 0) (by decide +kernel) (by decide)
    (moved32 s.pc len.state .x0 (.gpr 22)) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a61 := a60.next (z := (a60.state.writeReg64 .x1 ((a60.state.readReg64 .sp) + 64#64)).advancePC)
    e 58 (.addSubImm .W64 .ADD .x1 .sp 64 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc a60.state .x1 .sp 64) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a62 := a61.next (z := (a61.state.writeReg64 .x2 ((a61.state.readReg64 .sp) + 192#64)).advancePC)
    e 59 (.addSubImm .W64 .ADD .x2 .sp 192 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc a61.state .x2 .sp 192) rfl rfl rfl rfl rfl rfl rfl (by decide)
  let g := gate s a62.state c .name
  have ptr : g.readReg64 .x1 = (scratch s).address :=
    (gate_saved s a62.state c .name 1 (by decide)).trans (congrArg (· + 64#64) p.work.stack)
  have length : g.readReg64 .x2 = (scratch s).length :=
    (gate_saved s a62.state c .name 2 (by decide)).trans (congrArg (· + 192#64) p.work.stack)
  have cap : g.mem.read32 (scratch s).length = 128 :=
    (Discv5.ENREndpoint.ARM64.read32_same _ (fun j hj => gate_memory e a62.state c .name
      (local_span e (off := 192) (width := 4) (by decide) j hj))).trans (local_read32 _ _ _)
  have args : arguments g .name = request (scratch s) ep (allocated c.replies) .name := by
    have arg : g.readReg64 .x0 = ((u.readReg64 (.gpr 22)).truncate 32).zeroExtend 64 :=
      gate_saved s a62.state c .name 0 (by decide)
    simp only [arguments, arg, fd, length, ptr, cap, request]
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have loan : NativeLoan s g .name := by
    have stable := (gate_work e a62.work c .name).frame
    simp only [NativeLoan, ptr, length]
    exact ⟨local_write_loan e stable (off := 64) (by decide),
      local_read_loan e stable (off := 192) (by decide),local_write_loan e stable (off := 192) (by decide)⟩
  have run := Path.call .name a62 e (allocated c.replies)
    (by unfold throughBind beforeBind prefixOps; split <;>
      simp [visited, record, receipt, observed, request, Call.operation]) args loan
  exact ⟨_, run, (finish_kept _ _ _ _ 22 (by decide)).trans fd,
    (finish_kept _ _ _ _ 24 (by decide)).trans tls, finish_result _ _ _ _, local_read32 _ _ _,
    nameMemory e args⟩

theorem nameProjection (bound : Bound ep s c) :
    (reference .macos ep c.replies).output =
      (inspectName .macos c.replies (allocated c.replies)).output ∧
    nativeTrace (scratch s) ep c.toExchange = throughName s ep c ++
      (match c.replies.name with
       | .error _ => [record s ep c .close]
       | .ok _ => []) := by
  obtain ⟨out, log⟩ := configuredResult bound.1
  rw [out, log]
  cases reply : c.replies.name <;>
    simp only [throughName, throughBind, bindSocket, afterBind, bound.2.1, reply, issue,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, and_self]

def ReadyEndpoint (ep : UDPEndpoint) (s : State) (c : Environment) : Prop :=
  Bound ep s c ∧ (∃ addr, c.replies.name = .ok addr) ∧
    ∃ u, Path s c s u (initial ep) 61 150 (throughName s ep c) ∧
      u.readReg64 (.gpr 22) = (allocated c.replies).fd ∧ NameMemory s u c

theorem nameResult {owner : Nat} {r : ResourceState} (e : Entry ep s)
    (_env : Available ep owner r c) (bound : Bound ep s c) : Done ep s c ∨ ReadyEndpoint ep s c := by
  obtain ⟨u, p, fd, live, raw, err, mem⟩ := readName e bound
  unfold returned at raw
  cases reply : c.replies.name with
  | error code =>
    have d := p.sign e 24 66 true (by decide +kernel)
      (by rw [raw,reply]; change (0xffffffff#32).getLsbD 31 = true; decide +kernel) (by decide)
      (by change failed c.replies.name = _; rw [reply]; rfl)
    have exit := cleanup e d fd code live (err.trans (errno_failure (by simp [failureCode, reply, errorOf])))
      (by unfold throughName throughBind beforeBind prefixOps; split <;>
        simp [visited, record, receipt, observed, request, Call.operation])
      (bound := 256) (by decide)
    left
    obtain ⟨out, log⟩ := nameProjection bound
    unfold Done
    rw [out, log]
    simp only [inspectName, reply, rollback, winsock, dropStartup,
      Bool.false_eq_true, ↓reduceIte, issue, Bool.false_and]
    exact exit
  | ok addr =>
    have d := p.sign e 24 61 false (by decide +kernel)
      (by rw [raw,reply]; change (0#32).getLsbD 31 = false; decide +kernel) (by decide)
      (by change failed c.replies.name = _; rw [reply]; rfl)
    exact .inr ⟨bound, ⟨addr, reply⟩, d.state, d, fd, mem⟩

end Discv5.ShellOpen.ARM64.MacOS
