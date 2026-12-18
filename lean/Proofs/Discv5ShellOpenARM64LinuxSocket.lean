import Proofs.Discv5ShellOpenARM64LinuxControl

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Exchange}
  {i : Slot} {n : Nat} {effects : List Receipt}

theorem enter (e : Entry ep s) (native : Exchange) :
    ∃ r, Path s native s r (initial ep) 20 20 ∧ r.readReg64 (.gpr 9) = (family ep).toBitVec := by
  obtain ⟨tr, replay, len⟩ := parked_entry (native := native) e
  have pc : (parkedEvent s).pc = pcAt s.pc 8 := by
    change s.pc + 20#64 + 4#64 + 4#64 + 4#64 = s.pc + 32#64
    simp only [BitVec.add_assoc]
    rfl
  have start : Path s native s (parkedEvent s) (inspect s (parkedEvent s)) 8 8 :=
    ⟨parked_working e, pc, tr, replay, Nat.le_of_eq len⟩
  exact prepare start e

theorem selectFamily (e : Entry ep s) (p : Path s c t u v 20 n effects)
    (tag : u.readReg64 (.gpr 9) = (family ep).toBitVec) :
    ∃ r, Path s c t r v 27 (n + 7) effects ∧ r.readReg64 .x0 = domain .linux ep := by
  have a20 := p.next (z := (p.state.writeReg64 (.gpr 23) 97).advancePC)
    e 21 (.moveWide .W64 .MOVZ (.gpr 23) 97 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a21 := a20.next (z := (a20.state.writeReg64 .x0 2).advancePC)
    e 22 (.moveWide .W64 .MOVZ .x0 2 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have test := a21.cmp e 23 (family ep).toBitVec 4 (by decide +kernel) tag (by decide)
  cases ep with
  | ipv4 _ _ =>
    have done := test.cond e .EQ 16 27 true (by decide +kernel)
      (by change ConditionHolds .EQ (AddWithCarry64 4#64 (~~~4#64) true).2 = true; decide +kernel) (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s == 4#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, done.weaken (by omega), rfl⟩
  | ipv6 _ _ =>
    have other := test.cond e .EQ 16 24 false (by decide +kernel)
      (by change ConditionHolds .EQ (AddWithCarry64 6#64 (~~~4#64) true).2 = false; decide +kernel) (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s == 4#64) = _; rw [e.encoded.2.1]; rfl)
    have a24 := other.next (z := (other.state.writeReg64 .x0 10).advancePC)
      e 25 (.moveWide .W64 .MOVZ .x0 10 0) (by decide +kernel) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    have last := a24.cmp e 26 6 6 (by decide +kernel) tag (by decide)
    have done := last.cond e .NE 208 27 false (by decide +kernel)
      (by change ConditionHolds .NE (AddWithCarry64 6#64 (~~~6#64) true).2 = false; decide +kernel) (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s != 6#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, done, rfl⟩

theorem socketCall (e : Entry ep s) (native : Exchange) :
    ∃ r, Path s native s r (initial ep) 30 30 ∧
      arguments r .socket = .socket generic.socket (domain .linux ep) 2 0 := by
  obtain ⟨_, start, tag⟩ := enter e native
  obtain ⟨mid, p, dom⟩ := selectFamily e start tag
  have a27 := p.next (z := (p.state.writeReg64 .x1 2).advancePC)
    e 28 (.moveWide .W64 .MOVZ .x1 2 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a28 := a27.next (z := (a27.state.writeReg64 .x2 0).advancePC)
    e 29 (.moveWide .W64 .MOVZ .x2 0 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a29 := a28.next (z := (a28.state.writeReg64 (.gpr 8) 198).advancePC)
    e 30 (.moveWide .W64 .MOVZ (.gpr 8) 198 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  refine ⟨_, a29, ?_⟩
  change Call.socket 198 (mid.readReg64 .x0) 2 0 = _
  rw [dom]
  rfl

end Discv5.ShellOpen.ARM64.Linux
