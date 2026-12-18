import Proofs.Discv5ShellOpenARM64LinuxScratch

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Exchange}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

variable {owner : Nat} {r : ResourceState}

theorem optionCall (e : Entry ep s) (p : Path s c t u v 37 n effects)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) :
    ∃ z, Path s c t z v 45 (n + 8) (effects ++ [record s ep c .setOption]) ∧
      z.readReg64 (.gpr 22) = (allocated c.replies).fd ∧
      z.readReg64 .x0 = returned c.replies .setOption := by
  have zero := p.store32 e 38 196 .xzr 0 (by decide) (by decide) (by decide +kernel) rfl (by decide)
  have a38 := zero.next (z := (zero.state.writeReg64 .x0 (zero.state.readReg64 (.gpr 22))).advancePC)
    e 39 (.logicalShift .W64 .ORR .x0 .xzr (.gpr 22) .LSL 0) (by decide +kernel) (by decide)
    (moved s.pc zero.state .x0 (.gpr 22)) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a39 := a38.next (z := (a38.state.writeReg64 .x1 41).advancePC)
    e 40 (.moveWide .W64 .MOVZ .x1 41 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a40 := a39.next (z := (a39.state.writeReg64 .x2 26).advancePC)
    e 41 (.moveWide .W64 .MOVZ .x2 26 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a41 := a40.next (z := (a40.state.writeReg64 (.gpr 3) ((a40.state.readReg64 .sp) + 196#64)).advancePC)
    e 42 (.addSubImm .W64 .ADD (.gpr 3) .sp 196 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc a40.state (.gpr 3) .sp 196) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a42 := a41.next (z := (a41.state.writeReg64 (.gpr 4) 4).advancePC)
    e 43 (.moveWide .W64 .MOVZ (.gpr 4) 4 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a43 := a42.next (z := (a42.state.writeReg64 (.gpr 8) 208).advancePC)
    e 44 (.moveWide .W64 .MOVZ (.gpr 8) 208 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have args : arguments a43.state .setOption = request generic (scratch s) ep (allocated c.replies) .setOption := by
    change Call.setOption 208 (u.readReg64 (.gpr 22)) 41 26 (u.sp + 196#64) 4
      ((u.mem.write32 (localBase s + 196#64) 0).read32 (u.sp + 196#64)) = _
    rw [fd, p.work.stack, local_read32]
    rfl
  have loan : TrapLoan s a43.state .setOption := by
    change ReadLoan s a43.state (u.sp + 196#64) 4
    rw [p.work.stack]
    exact local_read_loan e a43.work.frame (off := 196) (by decide)
  exact ⟨_, Path.trap .setOption a43 e 45 (by decide) args (by decide) loan, fd, rfl⟩

def prefixOps (ep : UDPEndpoint) : List Operation :=
  if family ep = 6 then [.socket, .setOption] else [.socket]

def beforeBind (s : State) (ep : UDPEndpoint) (c : Exchange) : List Receipt :=
  (prefixOps ep).map (record s ep c)

def Configured (ep : UDPEndpoint) (s : State) (c : Exchange) : Prop :=
  (∃ h, c.replies.socket = .ok h) ∧ (family ep = 6 → c.replies.dual = .ok ()) ∧
    ∃ u, Path s c s u (initial ep) 47 47 (beforeBind s ep c) ∧
      u.readReg64 (.gpr 22) = (allocated c.replies).fd

theorem dualResult (e : Entry ep s) (env : Available ep owner r c) {h : Socket}
    (got : c.replies.socket = .ok h) (ipv6 : family ep = 6)
    (p : Path s c s u (initial ep) 37 37 [record s ep c .socket])
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) : Done ep s c ∨ Configured ep s c := by
  obtain ⟨mid, a, handle, raw⟩ := optionCall e p fd
  have valid := env.ready.dual
  unfold returned at raw
  cases reply : c.replies.dual with
  | error code =>
    rw [reply] at raw valid
    have b := a.testError e 46 72 104 true (by decide +kernel) (by decide) (by decide +kernel)
      (by rw [raw]; exact errorTaken (code := code) valid) (by decide)
      (by change failed c.replies.dual = _; rw [reply]; rfl)
    have exit := cleanup e b handle (errorWord code) raw (bound := 160) (by decide)
    left
    unfold Done nativeTrace schedule reference
    simp only [got, afterAcquire, ipv6, reply, winsock, darwin, Bool.false_eq_true, ↓reduceIte,
      acquire, setFamily, rollback, dropStartup, issue, Bool.false_and]
    exact exit
  | ok val =>
    cases val
    rw [reply] at raw
    have b := a.testError e 46 47 104 false (by decide +kernel) (by decide) (by decide +kernel)
      (by rw [raw]; change decide (2^64 ≤ (0#64).toNat + 4095) = false; decide +kernel) (by decide)
      (by change failed c.replies.dual = _; rw [reply]; rfl)
    refine .inr ⟨⟨h, got⟩, fun _ => reply, b.state, ?_, handle⟩
    unfold beforeBind prefixOps
    rw [if_pos ipv6]
    exact b

theorem configure (e : Entry ep s) (env : Available ep owner r c) :
    Done ep s c ∨ Configured ep s c := by
  cases got : c.replies.socket with
  | error err => exact .inl (denied e env got)
  | ok sock =>
    obtain ⟨mid, p, fd⟩ := familyBranch e env got
    by_cases ipv6 : family ep = 6
    · rw [if_pos ipv6] at p
      exact dualResult e env got ipv6 p fd
    · rw [if_neg ipv6] at p
      refine .inr ⟨⟨sock, got⟩, fun yes => (ipv6 yes).elim, mid, ?_, fd⟩
      unfold beforeBind prefixOps
      rw [if_neg ipv6]
      exact p.weaken (by decide)

end Discv5.ShellOpen.ARM64.Linux
