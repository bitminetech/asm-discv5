import Proofs.Discv5ShellOpenARM64MacOSRollback

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

variable {owner : Nat} {r : ResourceState}

open Discv5.ShellOpen.Linux (allocated)

structure Available (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Environment) : Prop where
  ready : Ready .macos ep owner r c.replies
  tls : c.tls = host.tls

def Done (ep : UDPEndpoint) (s : State) (c : Environment) : Prop :=
  Complete ep s c (reference .macos ep c.replies).output
    (nativeTrace (scratch s) ep c.toExchange) 256

theorem denied (e : Entry ep s) (env : Available ep owner r c) {code : UInt32}
    (reply : c.replies.socket = .error code) : Done ep s c := by
  obtain ⟨u, p, raw, err, live⟩ := socketReply e env.tls
  have a := p.sign e 152 70 true (by decide +kernel)
    (by rw [raw,returned,reply]; change (0xffffffff#32).getLsbD 31 = true; decide +kernel) (by decide)
    (by change failed c.replies.socket = _; rw [reply]; rfl)
  have b := a.readError e 71 code live
    (err.trans (errno_failure (by simp [failureCode, reply, errorOf]))) (by decide +kernel) (by decide)
  have completed := report e b (errorWord code) rfl (bound := 256) (by decide)
  unfold Done nativeTrace schedule reference
  simp only [reply, winsock, darwin, Bool.false_eq_true, ↓reduceIte, acquire, dropStartup, issue]
  exact completed

omit host in
theorem signed_fd (s : State) (clear : (s.readReg32 .x0).getLsbD 31 = false) :
    evalBitfield .W64 .SBFM (s.readReg64 (.gpr 22)) (s.readReg64 .x0) 0 31 =
      (s.readReg32 .x0).signExtend 64 := by
  have bit : (s.readReg64 .x0).getLsbD 31 = false := by
    simpa [State.readReg32] using clear
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (show (s.readReg32 .x0).msb = false from clear)]
  change (((s.readReg64 .x0 >>> (0 : Nat)) &&& 0xffffffff#64) |||
    ((if (s.readReg64 .x0).getLsbD 31 then 0xffffffffffffffff#64 else 0#64) &&& ~~~0xffffffff#64)) = _
  rw [bit, BitVec.ushiftRight_zero]
  simp only [Bool.false_eq_true, if_false, BitVec.zero_and, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (s.readReg64 .x0).toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [State.readReg32, BitVec.truncate, BitVec.toNat_setWidth]
  omega

theorem acquired (e : Entry ep s) (env : Available ep owner r c) {h : Socket}
    (reply : c.replies.socket = .ok h) :
    ∃ u, Path s c s u (initial ep) 34 60 [record s ep c .errnoAddress, record s ep c .socket] ∧
      u.readReg64 (.gpr 22) = (allocated c.replies).fd ∧ TLS u := by
  obtain ⟨u, p, raw, _, tls⟩ := socketReply e env.tls
  have valid := env.ready.socket
  rw [reply] at valid
  rw [returned,reply] at raw
  obtain ⟨clear, sign⟩ := descriptor (r := r) (h := h) valid
  have flag : (u.readReg32 .x0).getLsbD 31 = false := by rw [raw]; exact clear
  have a := p.sign e 152 33 false (by decide +kernel) flag (by decide)
    (by change failed c.replies.socket = _; rw [reply]; rfl)
  have step : (userProgram s.pc).evalInst (.bitfield .W64 .SBFM (.gpr 22) .x0 0 31) a.state =
      (a.state.writeReg64 (.gpr 22) h.fd).advancePC := by
    change (a.state.writeReg64 (.gpr 22)
      (evalBitfield .W64 .SBFM (u.readReg64 (.gpr 22)) (u.readReg64 .x0) 0 31)).advancePC = _
    rw [signed_fd u flag, raw]; exact congrArg (fun v => (a.state.writeReg64 (.gpr 22) v).advancePC) sign
  have b := a.next e 34 _ (by decide +kernel) (by decide) step rfl rfl rfl rfl rfl rfl rfl (by decide)
  exact ⟨_, b, by rw [allocated,reply]; rfl, tls⟩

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
  have step := Discv5.ShellSockaddr.ARM64.eval_load64 .macos s.pc u dst 20 8#64 loan.2
  have tag : u.mem.read64 ((context s).base + 8#64) = (family ep).toBitVec :=
    congrFun p.work.surface Cell.tag
  rw [p.work.contextAddr, tag] at step
  rcases allowed with rfl | rfl <;>
    exact p.next e j _ encoding (by decide) step rfl rfl rfl rfl rfl rfl rfl adjacent loan (congrArg (· + 8#64) p.work.contextAddr)

theorem familyBranch (e : Entry ep s) (env : Available ep owner r c) {h : Socket}
    (reply : c.replies.socket = .ok h) :
    ∃ u, Path s c s u (initial ep) (if family ep = 6 then 37 else 45) 63
      [record s ep c .errnoAddress, record s ep c .socket] ∧ u.readReg64 (.gpr 22) = (allocated c.replies).fd ∧ TLS u := by
  obtain ⟨u, p, fd, tls⟩ := acquired e env reply
  have a := p.contextTag e 9 35 (by decide +kernel) (by decide) (.inl rfl)
  have b := a.cmp e 36 (family ep).toBitVec 6 (by decide +kernel) rfl (by decide)
  cases ep with
  | ipv4 addr port =>
    have d := b.cond e .NE 36 45 true (by decide +kernel)
      (by change ConditionHolds .NE (AddWithCarry64 4#64 (~~~6#64) true).2 = true; decide +kernel)
      (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s != 6#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, d, fd, tls⟩
  | ipv6 addr port =>
    have d := b.cond e .NE 36 37 false (by decide +kernel)
      (by change ConditionHolds .NE (AddWithCarry64 6#64 (~~~6#64) true).2 = false; decide +kernel)
      (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s != 6#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, d, fd, tls⟩

end Discv5.ShellOpen.ARM64.MacOS
