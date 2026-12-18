import Proofs.Discv5ShellOpenARM64MacOSAcquire

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

open Discv5.ShellOpen.Linux (allocated)

variable {owner : Nat} {r : ResourceState}

theorem optionCall (e : Entry ep s) (p : Path s c s u v 37 n effects)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) (tls : TLS u)
    (unused : .setOption ∉ visited effects) :
    ∃ z, Path s c s z v 44 (n + 20) (effects ++ [record s ep c .setOption]) ∧
      z.readReg64 (.gpr 22) = (allocated c.replies).fd ∧
      TLS z ∧ z.readReg32 .x0 = (returned c.toExchange .setOption).truncate 32 ∧
      z.mem.read32 host.tls = errno c.toExchange .setOption := by
  have zero := p.store32 e 38 196 .xzr 0 (by decide) (by decide) (by decide +kernel) rfl (by decide)
  have a38 := zero.next (z := (zero.state.writeReg64 .x0 ((zero.state.readReg32 (.gpr 22)).zeroExtend 64)).advancePC)
    e 39 (.logicalShift .W32 .ORR .x0 .xzr (.gpr 22) .LSL 0) (by decide +kernel) (by decide)
    (moved32 s.pc zero.state .x0 (.gpr 22)) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a39 := a38.next (z := (a38.state.writeReg64 .x1 41).advancePC)
    e 40 (.moveWide .W32 .MOVZ .x1 41 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a40 := a39.next (z := (a39.state.writeReg64 .x2 27).advancePC)
    e 41 (.moveWide .W32 .MOVZ .x2 27 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a41 := a40.next (z := (a40.state.writeReg64 (.gpr 3) ((a40.state.readReg64 .sp) + 196#64)).advancePC)
    e 42 (.addSubImm .W64 .ADD (.gpr 3) .sp 196 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc a40.state (.gpr 3) .sp 196) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a42 := a41.next (z := (a41.state.writeReg64 (.gpr 4) 4).advancePC)
    e 43 (.moveWide .W32 .MOVZ (.gpr 4) 4 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  let g := gate s a42.state c .setOption
  have ptr : g.readReg64 (.gpr 3) = localBase s + 196#64 := by
    exact (gate_saved s a42.state c .setOption 3 (by decide)).trans (congrArg (· + 196#64) p.work.stack)
  have data : g.mem.read32 (localBase s + 196#64) = 0 :=
    (Discv5.ENREndpoint.ARM64.read32_same _ (fun j hj => gate_memory e a42.state c .setOption
      (local_span e (off := 196) (width := 4) (by decide) j hj))).trans (local_read32 _ _ _)
  have args : arguments g .setOption = request (scratch s) ep (allocated c.replies) .setOption := by
    have arg0 : g.readReg64 .x0 = ((u.readReg64 (.gpr 22)).truncate 32).zeroExtend 64 :=
      gate_saved s a42.state c .setOption 0 (by decide)
    have arg1 : g.readReg64 .x1 = 41 := gate_saved s a42.state c .setOption 1 (by decide)
    have arg2 : g.readReg64 .x2 = 27 := gate_saved s a42.state c .setOption 2 (by decide)
    have arg4 : g.readReg64 (.gpr 4) = 4 := gate_saved s a42.state c .setOption 4 (by decide)
    simp only [arguments, ptr, data, arg0, arg1, arg2, arg4, fd, request]
    simp [scratch, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have loan : NativeLoan s g .setOption := by
    change ReadLoan s g (g.readReg64 (.gpr 3)) 4
    rw [ptr]
    exact local_read_loan e (gate_work e a42.work c .setOption).frame (off := 196) (by decide)
  have run := Path.call .setOption a42 e (allocated c.replies) unused args loan
  exact ⟨_, run, (finish_kept _ _ _ _ 22 (by decide)).trans fd,
    (finish_kept _ _ _ _ 24 (by decide)).trans tls, finish_result _ _ _ _, local_read32 _ _ _⟩

def prefixOps (ep : UDPEndpoint) : List Operation :=
  if family ep = 6 then [.errnoAddress, .socket, .setOption] else [.errnoAddress, .socket]

def beforeBind (s : State) (ep : UDPEndpoint) (c : Environment) : List Receipt :=
  (prefixOps ep).map (record s ep c)

def Configured (ep : UDPEndpoint) (s : State) (c : Environment) : Prop :=
  (∃ h, c.replies.socket = .ok h) ∧ (family ep = 6 → c.replies.dual = .ok ()) ∧
    ∃ u, Path s c s u (initial ep) 45 84 (beforeBind s ep c) ∧
      u.readReg64 (.gpr 22) = (allocated c.replies).fd ∧ TLS u

theorem dualResult (e : Entry ep s) (_env : Available ep owner r c) {h : Socket}
    (got : c.replies.socket = .ok h) (ipv6 : family ep = 6)
    (p : Path s c s u (initial ep) 37 63 [record s ep c .errnoAddress, record s ep c .socket])
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) (tls : TLS u) : Done ep s c ∨ Configured ep s c := by
  obtain ⟨mid, a, handle, keep, raw, err⟩ := optionCall e p fd tls
    (by simp [visited, record, receipt, observed, request, Call.operation])
  unfold returned at raw
  cases reply : c.replies.dual with
  | error code =>
    have b := a.sign e 88 66 true (by decide +kernel)
      (by rw [raw, reply]; change (0xffffffff#32).getLsbD 31 = true; decide +kernel) (by decide)
      (by change failed c.replies.dual = _; rw [reply]; rfl)
    have exit := cleanup e b handle code keep (err.trans (errno_failure (by simp [failureCode, reply, errorOf])))
      (by simp [visited, record, receipt, observed, request, Call.operation]) (bound := 256) (by decide)
    left
    unfold Done nativeTrace schedule reference
    simp only [got, afterAcquire, ipv6, reply, winsock, darwin, Bool.false_eq_true, ↓reduceIte,
      acquire, setFamily, rollback, dropStartup, issue, Bool.false_and]
    exact exit
  | ok val =>
    cases val
    have b := a.sign e 88 45 false (by decide +kernel)
      (by rw [raw,reply]; change (0#32).getLsbD 31 = false; decide +kernel) (by decide)
      (by change failed c.replies.dual = _; rw [reply]; rfl)
    refine .inr ⟨⟨h, got⟩, fun _ => reply, b.state, ?_, handle, keep⟩
    unfold beforeBind prefixOps
    rw [if_pos ipv6]
    exact b

theorem configure (e : Entry ep s) (env : Available ep owner r c) :
    Done ep s c ∨ Configured ep s c := by
  cases got : c.replies.socket with
  | error err => exact .inl (denied e env got)
  | ok sock =>
    obtain ⟨mid, p, fd, tls⟩ := familyBranch e env got
    by_cases ipv6 : family ep = 6
    · rw [if_pos ipv6] at p
      exact dualResult e env got ipv6 p fd tls
    · rw [if_neg ipv6] at p
      refine .inr ⟨⟨sock, got⟩, fun yes => (ipv6 yes).elim, mid, ?_, fd, tls⟩
      unfold beforeBind prefixOps
      rw [if_neg ipv6]
      exact p.weaken (by decide)

end Discv5.ShellOpen.ARM64.MacOS
