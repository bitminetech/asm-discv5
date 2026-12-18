import Proofs.Discv5ShellOpenARM64MacOSControl

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellOpen.Linux (allocated)

def record (s : State) (ep : UDPEndpoint) (c : Environment) :=
  receipt (scratch s) ep (allocated c.replies) c.toExchange

def TLS (s : State) := s.readReg64 (.gpr 24) = host.tls

theorem enter (e : Entry ep s) (native : Environment) (tls : native.tls = host.tls) :
    ∃ r, Path s native s r (initial ep) 22 35 [record s ep native .errnoAddress] ∧
      r.readReg64 (.gpr 9) = (family ep).toBitVec ∧ TLS r := by
  obtain ⟨tr, replay, len⟩ := parked_entry (native := native) e
  have pc : (parkedEvent s).pc = pcAt s.pc 8 := by
    change s.pc + 20#64 + 4#64 + 4#64 + 4#64 = s.pc + 32#64
    simp only [BitVec.add_assoc]
    rfl
  have start : Path s native s (parkedEvent s) (inspect s (parkedEvent s)) 8 8 :=
    ⟨parked_working e, pc, tr, replay, Nat.le_of_eq len⟩
  have ptr := Path.call .errnoAddress start e (allocated native.replies) (by simp [visited]) rfl
  have keep := ptr.next (z := (ptr.state.writeReg64 (.gpr 24) (ptr.state.readReg64 .x0)).advancePC)
    e 10 (.logicalShift .W64 .ORR (.gpr 24) .xzr .x0 .LSL 0) (by decide +kernel) (by decide)
    (moved _ _ _ _) rfl rfl rfl rfl rfl rfl rfl (by decide)
  obtain ⟨mid, path, tag, saved⟩ := prepare keep e
  exact ⟨mid, path, tag, saved.trans tls⟩

theorem selectFamily (e : Entry ep s) (p : Path s c t u v 22 n effects)
    (tag : u.readReg64 (.gpr 9) = (family ep).toBitVec) :
    ∃ r, Path s c t r v 29 (n + 7) effects ∧ r.readReg64 .x0 = domain .macos ep ∧
      r.readReg64 (.gpr 24) = u.readReg64 (.gpr 24) := by
  have a20 := p.next (z := (p.state.writeReg64 (.gpr 23) 47).advancePC)
    e 23 (.moveWide .W64 .MOVZ (.gpr 23) 47 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a21 := a20.next (z := (a20.state.writeReg64 .x0 2).advancePC)
    e 24 (.moveWide .W32 .MOVZ .x0 2 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have test := a21.cmp e 25 (family ep).toBitVec 4 (by decide +kernel) tag (by decide)
  cases ep with
  | ipv4 _ _ =>
    have done := test.cond e .EQ 16 29 true (by decide +kernel)
      (by change ConditionHolds .EQ (AddWithCarry64 4#64 (~~~4#64) true).2 = true; decide +kernel) (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s == 4#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, done.weaken (by omega), rfl, rfl⟩
  | ipv6 _ _ =>
    have other := test.cond e .EQ 16 26 false (by decide +kernel)
      (by change ConditionHolds .EQ (AddWithCarry64 6#64 (~~~4#64) true).2 = false; decide +kernel) (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s == 4#64) = _; rw [e.encoded.2.1]; rfl)
    have a24 := other.next (z := (other.state.writeReg64 .x0 30).advancePC)
      e 27 (.moveWide .W32 .MOVZ .x0 30 0) (by decide +kernel) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    have last := a24.cmp e 28 6 6 (by decide +kernel) tag (by decide)
    have done := last.cond e .NE 172 29 false (by decide +kernel)
      (by change ConditionHolds .NE (AddWithCarry64 6#64 (~~~6#64) true).2 = false; decide +kernel) (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s != 6#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, done, rfl, rfl⟩

theorem socketReply (e : Entry ep s) (tls : c.tls = host.tls) :
    ∃ r, Path s c s r (initial ep) 32 58 [record s ep c .errnoAddress, record s ep c .socket] ∧
      r.readReg32 .x0 = (returned c.toExchange .socket).truncate 32 ∧
      r.mem.read32 host.tls = errno c.toExchange .socket ∧ TLS r := by
  obtain ⟨_, start, tag, live⟩ := enter e c tls
  obtain ⟨mid, p, dom, keep⟩ := selectFamily e start tag
  have a27 := p.next (z := (p.state.writeReg64 .x1 2).advancePC)
    e 30 (.moveWide .W32 .MOVZ .x1 2 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a28 := a27.next (z := (a27.state.writeReg64 .x2 0).advancePC)
    e 31 (.moveWide .W32 .MOVZ .x2 0 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have args : arguments (gate s a28.state c .socket) .socket =
      request (scratch s) ep (allocated c.replies) .socket := by
    unfold gate atApi
    split <;> change Call.socket ((mid.readReg64 .x0).truncate 32) 2 0 = _ <;> rw [dom] <;> rfl
  have call := Path.call .socket a28 e (allocated c.replies)
    (by simp [visited, record, receipt, observed, request, Call.operation]) args
  exact ⟨_, call, finish_result _ _ _ _, local_read32 _ _ _,
    (finish_kept _ _ _ _ 24 (by decide)).trans (keep.trans live)⟩

end Discv5.ShellOpen.ARM64.MacOS
