import Proofs.Discv5ShellOpenARM64WindowsSocket

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt} {old : Option UInt32}

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellEndpoint (Sockaddr)

open Discv5.ShellOpen.Linux (allocated)
open Discv5.ShellClose.Linux (closed)

variable {owner : Nat} {r : ResourceState}

theorem denied (e : Entry ep s) (bytes : StartupBytes s c) (version : c.replies.startup = .ok 0x202)
    {err : UInt32} (reply : c.replies.socket = .error err) :
    Complete ep s c (dropStartup .windows c.replies (errorWord err)).output
      (socketLog s ep c ++ [entryReceipt s ep c .lastError (some err), entryReceipt s ep c .cleanup]) 220 := by
  obtain ⟨u, p, raw⟩ := socketCall e bytes version
  rw [reply] at p
  rw [returned, reply] at raw
  obtain ⟨_, test, eq, _⟩ := socketTest e p
  have failure := test.cond e .EQ 204 99 true (by decide +kernel)
    (by rw [eq, raw]; rfl) (by decide)
    (by change failed c.replies.socket = true; rw [reply]; rfl)
  have last := Path.call (old := some err) .socketError failure e (allocated c.replies)
    rfl trivial (by exact ⟨fun _ => rfl, fun _ => rfl⟩)
  have saved := last.keepError e 101 err (by decide +kernel)
    ((Site.lowResult .socketError).trans (error_low err)) (by decide)
  exact cleanup e saved (errorWord err) rfl (by decide)

theorem acquired (e : Entry ep s) (env : Ready .windows ep owner r c.replies)
    (bytes : StartupBytes s c) (version : c.replies.startup = .ok 0x202)
    {h : Socket} (reply : c.replies.socket = .ok h) :
    ∃ u, Path s c s u (started ep) 50 56 (socketLog s ep c) ∧
      u.readReg64 (.gpr 22) = (allocated c.replies).fd := by
  obtain ⟨u, p, raw⟩ := socketCall e bytes version
  rw [reply] at p
  rw [returned, reply] at raw
  have valid := env.socket
  rw [reply] at valid
  obtain ⟨_, test, eq, kept⟩ := socketTest e p
  have success := test.cond e .EQ 204 49 false (by decide +kernel)
    (by rw [eq, raw]; exact beq_eq_false_iff_ne.mpr valid.1) (by decide)
    (by change failed c.replies.socket = false; rw [reply]; rfl)
  have next := success.next (z := (success.state.writeReg64 (.gpr 22) (success.state.readReg64 .x0)).advancePC)
    e 50 (.logicalShift .W64 .ORR (.gpr 22) .xzr .x0 .LSL 0) (by decide +kernel) (by decide)
    (moved s.pc success.state (.gpr 22) .x0) rfl rfl rfl rfl rfl rfl rfl (by decide)
  refine ⟨_, next, ?_⟩
  rw [allocated, reply]
  exact kept.trans raw

theorem familyBranch (e : Entry ep s) (env : Ready .windows ep owner r c.replies)
    (bytes : StartupBytes s c) (version : c.replies.startup = .ok 0x202) {h : Socket}
    (reply : c.replies.socket = .ok h) :
    ∃ u, Path s c s u (started ep) (if family ep = 6 then 53 else 61) 59
      (socketLog s ep c) ∧ u.readReg64 (.gpr 22) = (allocated c.replies).fd := by
  obtain ⟨u, p, fd⟩ := acquired e env bytes version reply
  have a := p.contextTag e 9 51 (by decide +kernel) (by decide) (.inl rfl)
  have b := a.cmp e 52 (family ep).toBitVec 6 (by decide +kernel) rfl (by decide)
  cases ep with
  | ipv4 addr port =>
    have d := b.cond e .NE 36 61 true (by decide +kernel)
      (by change ConditionHolds .NE (AddWithCarry64 4#64 (~~~6#64) true).2 = true; decide +kernel)
      (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s != 6#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, d, fd⟩
  | ipv6 addr port =>
    have d := b.cond e .NE 36 53 false (by decide +kernel)
      (by change ConditionHolds .NE (AddWithCarry64 6#64 (~~~6#64) true).2 = false; decide +kernel)
      (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s != 6#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, d, fd⟩

end Discv5.ShellOpen.ARM64.Windows
