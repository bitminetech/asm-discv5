import Proofs.Discv5ShellOpenARM64LinuxRollback

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Exchange}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

variable {owner : Nat} {r : ResourceState}

def Done (ep : UDPEndpoint) (s : State) (c : Exchange) : Prop :=
  Complete ep s c (reference .linux ep c.replies).output
    (nativeTrace generic (scratch s) ep c) 160

theorem socketReply (e : Entry ep s) (native : Exchange) :
    ∃ u, Path s native s u (initial ep) 31 31 [record s ep native .socket] ∧
      u.readReg64 .x0 = result Socket.fd native.replies.socket := by
  obtain ⟨_, p, args⟩ := socketCall e native
  exact ⟨_, Path.trap .socket p e 31 (by decide) args (by decide), rfl⟩

theorem denied (e : Entry ep s) (env : Available ep owner r c) {code : UInt32}
    (reply : c.replies.socket = .error code) : Done ep s c := by
  obtain ⟨u, p, raw⟩ := socketReply e c
  have valid := env.ready.socket
  rw [reply] at raw valid
  have a := p.testError e 32 77 180 true (by decide +kernel) (by decide) (by decide +kernel)
    (by rw [raw]; exact errorTaken (code := code) valid) (by decide)
      (by change failed c.replies.socket = _; rw [reply]; rfl)
  have b := a.negateError e 78 (errorWord code) raw (by decide +kernel) (by decide)
  have completed := report e b (errorWord code) rfl (bound := 160) (by decide)
  unfold Done nativeTrace schedule reference
  simp only [reply, winsock, darwin, Bool.false_eq_true, ↓reduceIte, acquire, dropStartup, issue]
  exact completed

theorem acquired (e : Entry ep s) (env : Available ep owner r c) {h : Socket}
    (reply : c.replies.socket = .ok h) :
    ∃ u, Path s c s u (initial ep) 34 34 [record s ep c .socket] ∧
      u.readReg64 (.gpr 22) = (allocated c.replies).fd := by
  obtain ⟨u, p, raw⟩ := socketReply e c
  have valid := env.ready.socket
  rw [reply] at raw valid
  have fit := descriptorCase (h := h) (r := r) valid
  rw [BitVec.lt_def] at fit
  change h.fd.toNat < 18446744073709547521 at fit
  have clear : decide (2^64 ≤ (u.readReg64 .x0).toNat + 4095) = false := by
    rw [raw, decide_eq_false_iff_not]
    change ¬ 2^64 ≤ h.fd.toNat + 4095
    omega
  have a := p.testError e 32 33 180 false (by decide +kernel) (by decide) (by decide +kernel)
    clear (by decide)
      (by change failed c.replies.socket = _; rw [reply]; rfl)
  have a33 := a.next (z := (a.state.writeReg64 (.gpr 22) (a.state.readReg64 .x0)).advancePC)
    e 34 (.logicalShift .W64 .ORR (.gpr 22) .xzr .x0 .LSL 0) (by decide +kernel) (by decide)
    (moved s.pc a.state (.gpr 22) .x0) rfl rfl rfl rfl rfl rfl rfl (by decide)
  refine ⟨_, a33, ?_⟩
  change u.readReg64 .x0 = _
  rw [raw, allocated, reply]
  rfl

theorem Path.contextTag (p : Path s c t u (initial ep) i n effects) (e : Entry ep s)
    (dst : BitVec 5) (j : Slot)
    (encoding : decoded i = some (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr 20) 8)))
    (adjacent : i.val * 4 + 4 = j.val * 4)
    (allowed : dst = 9 ∨ dst = 1) :
    Path s c t (u.writeReg64 (.gpr dst) (family ep).toBitVec).advancePC
      (initial ep) j (n + 1) effects := by
  have loan : ReadLoan s u (u.readReg64 (.gpr 20) + 8#64) 8 := by
    rw [p.work.contextAddr]
    exact read_loan e p.work.frame (r := context s) (by simp [readableRegions])
      (off := 8) (width := 8) (of_decide_eq_true rfl)
  have step := Discv5.ShellSockaddr.ARM64.eval_load64 .linux s.pc u dst 20 8#64 loan.2
  have tag : u.mem.read64 ((context s).base + 8#64) = (family ep).toBitVec :=
    congrFun p.work.surface Cell.tag
  rw [p.work.contextAddr, tag] at step
  rcases allowed with rfl | rfl <;>
    exact p.next e j _ encoding (by decide) step rfl rfl rfl rfl rfl rfl rfl adjacent loan (congrArg (· + 8#64) p.work.contextAddr)

theorem familyBranch (e : Entry ep s) (env : Available ep owner r c) {h : Socket}
    (reply : c.replies.socket = .ok h) :
    ∃ u, Path s c s u (initial ep) (if family ep = 6 then 37 else 47) 37
      [record s ep c .socket] ∧ u.readReg64 (.gpr 22) = (allocated c.replies).fd := by
  obtain ⟨u, p, fd⟩ := acquired e env reply
  have a := p.contextTag e 9 35 (by decide +kernel) (by decide) (.inl rfl)
  have b := a.cmp e 36 (family ep).toBitVec 6 (by decide +kernel) rfl (by decide)
  cases ep with
  | ipv4 addr port =>
    have d := b.cond e .NE 44 47 true (by decide +kernel)
      (by change ConditionHolds .NE (AddWithCarry64 4#64 (~~~6#64) true).2 = true; decide +kernel)
      (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s != 6#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, d, fd⟩
  | ipv6 addr port =>
    have d := b.cond e .NE 44 37 false (by decide +kernel)
      (by change ConditionHolds .NE (AddWithCarry64 6#64 (~~~6#64) true).2 = false; decide +kernel)
      (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s != 6#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, d, fd⟩

end Discv5.ShellOpen.ARM64.Linux
