import Proofs.Discv5ShellOpenARM64LinuxName

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Exchange}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellClose.Windows (ResourceState)

def throughName (s : State) (ep : UDPEndpoint) (c : Exchange) :=
  throughBind s ep c ++ [record s ep c .name]

def NameMemory (s z : State) (c : Exchange) : Prop :=
  ∃ m, z.mem = applyWrites m (scratch s).address (scratch s).length c.writes

theorem readName (e : Entry ep s) (bound : Bound ep s c) :
    ∃ z, Path s c s z (initial ep) 65 89 (throughName s ep c) ∧
      z.readReg64 (.gpr 22) = (allocated c.replies).fd ∧
      z.readReg64 .x0 = returned c.replies .name ∧ NameMemory s z c := by
  obtain ⟨u, p, fd⟩ := bound.2.2
  have a58 := p.next (z := (p.state.writeReg64 (.gpr 9) 128).advancePC)
    e 59 (.moveWide .W32 .MOVZ (.gpr 9) 128 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have len := a58.store32 e 60 192 (.gpr 9) 128 (by decide) (by decide) (by decide +kernel)
    rfl (by decide)
  have a60 := len.next (z := (len.state.writeReg64 .x0 (len.state.readReg64 (.gpr 22))).advancePC)
    e 61 (.logicalShift .W64 .ORR .x0 .xzr (.gpr 22) .LSL 0) (by decide +kernel) (by decide)
    (moved s.pc len.state .x0 (.gpr 22)) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a61 := a60.next (z := (a60.state.writeReg64 .x1 ((a60.state.readReg64 .sp) + 64#64)).advancePC)
    e 62 (.addSubImm .W64 .ADD .x1 .sp 64 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc a60.state .x1 .sp 64) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a62 := a61.next (z := (a61.state.writeReg64 .x2 ((a61.state.readReg64 .sp) + 192#64)).advancePC)
    e 63 (.addSubImm .W64 .ADD .x2 .sp 192 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc a61.state .x2 .sp 192) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a63 := a62.next (z := (a62.state.writeReg64 (.gpr 8) 204).advancePC)
    e 64 (.moveWide .W64 .MOVZ (.gpr 8) 204 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have source : a63.state.readReg64 .x1 = (scratch s).address := by
    change u.sp + 64#64 = _
    rw [p.work.stack]; rfl
  have length : a63.state.readReg64 .x2 = (scratch s).length := by
    change u.sp + 192#64 = _
    rw [p.work.stack]; rfl
  have args : arguments a63.state .name = request generic (scratch s) ep (allocated c.replies) .name := by
    change Call.name 204 (u.readReg64 (.gpr 22)) (u.sp + 64#64) (u.sp + 192#64)
      ((u.mem.write32 (localBase s + 192#64) 128).read32 (u.sp + 192#64)) = _
    rw [fd, p.work.stack, local_read32]
    rfl
  exact ⟨_, nameTrap a63 e source length args, fd, rfl, a63.state.mem, rfl⟩

theorem nameProjection (bound : Bound ep s c) :
    (reference .linux ep c.replies).output =
      (inspectName .linux c.replies (allocated c.replies)).output ∧
    nativeTrace generic (scratch s) ep c = throughName s ep c ++
      (match c.replies.name with
       | .error _ => [record s ep c .close]
       | .ok _ => []) := by
  obtain ⟨out, log⟩ := configuredResult bound.1
  rw [out, log]
  cases reply : c.replies.name <;>
    simp only [throughName, throughBind, bindSocket, afterBind, bound.2.1, reply, issue,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, and_self]

def ReadyEndpoint (ep : UDPEndpoint) (s : State) (c : Exchange) : Prop :=
  Bound ep s c ∧ (∃ addr, c.replies.name = .ok addr) ∧
    ∃ u, Path s c s u (initial ep) 67 91 (throughName s ep c) ∧
      u.readReg64 (.gpr 22) = (allocated c.replies).fd ∧ NameMemory s u c

theorem nameResult {owner : Nat} {r : ResourceState} (e : Entry ep s)
    (env : Available ep owner r c) (bound : Bound ep s c) : Done ep s c ∨ ReadyEndpoint ep s c := by
  obtain ⟨u, p, fd, raw, mem⟩ := readName e bound
  have valid := env.ready.name
  unfold returned at raw
  cases reply : c.replies.name with
  | error code =>
    rw [reply] at raw valid
    have d := p.testError e 66 72 24 true (by decide +kernel) (by decide) (by decide +kernel)
      (by rw [raw]; exact errorTaken (code := code) valid) (by decide)
      (by change failed c.replies.name = _; rw [reply]; rfl)
    have exit := cleanup e d fd (errorWord code) raw (bound := 160) (by decide)
    left
    obtain ⟨out, log⟩ := nameProjection bound
    unfold Done
    rw [out, log]
    simp only [inspectName, reply, rollback, winsock, dropStartup,
      Bool.false_eq_true, ↓reduceIte, issue, Bool.false_and]
    exact exit
  | ok addr =>
    rw [reply] at raw
    have d := p.testError e 66 67 24 false (by decide +kernel) (by decide) (by decide +kernel)
      (by rw [raw]; change decide (2^64 ≤ (0#64).toNat + 4095) = false; decide +kernel) (by decide)
      (by change failed c.replies.name = _; rw [reply]; rfl)
    exact .inr ⟨bound, ⟨addr, reply⟩, d.state, d, fd, mem⟩

end Discv5.ShellOpen.ARM64.Linux
