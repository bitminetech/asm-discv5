import Proofs.Discv5ShellOpenARM64WindowsCleanup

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

theorem Path.contextTag (p : Path s c t u (started ep) i n effects) (e : Entry ep s)
    (dst : BitVec 5) (j : Slot)
    (encoding : decoded i = some (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr 20) 8)))
    (adjacent : i.val * 4 + 4 = j.val * 4)
    (allowed : dst = 9 ∨ dst = 1) :
    Path s c t (u.writeReg64 (.gpr dst) (family ep).toBitVec).advancePC
      (started ep) j (n + 1) effects := by
  have loan : ReadLoan s u (u.readReg64 (.gpr 20) + 8#64) 8 := by
    rw [p.work.contextAddr]
    exact read_loan e p.work.frame (r := context s) (by simp [readableRegions])
      (off := 8) (width := 8) (of_decide_eq_true rfl)
  have step := Discv5.ShellSockaddr.ARM64.eval_load64 .windows s.pc u dst 20 8#64 loan.2
  have tag : u.mem.read64 ((context s).base + 8#64) = (family ep).toBitVec :=
    congrFun p.work.surface Cell.tag
  rw [p.work.contextAddr, tag] at step
  rcases allowed with rfl | rfl <;>
    exact p.next e j _ encoding (by decide) step rfl rfl rfl rfl rfl rfl rfl adjacent loan (congrArg (· + 8#64) p.work.contextAddr)

theorem domainChoice (e : Entry ep s) (p : Path s c t u (started ep) 39 n effects) :
    ∃ r, Path s c t r (started ep) 44 (n+5) effects ∧ r.readReg64 .x0 = domain .windows ep := by
  have tag := p.contextTag e 9 40 (by decide +kernel) (by decide) (.inl rfl)
  have v4 := tag.next (z := (tag.state.writeReg64 .x0 2).advancePC)
    e 41 (.moveWide .W32 .MOVZ .x0 2 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have test := v4.cmp e 42 (family ep).toBitVec 4 (by decide +kernel) rfl (by decide)
  cases ep with
  | ipv4 _ _ =>
    have done := test.cond e .EQ 8 44 true (by decide +kernel)
      (by change ConditionHolds .EQ (AddWithCarry64 4#64 (~~~4#64) true).2 = true; decide +kernel) (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s == 4#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, done.weaken (by omega), rfl⟩
  | ipv6 _ _ =>
    have other := test.cond e .EQ 8 43 false (by decide +kernel)
      (by change ConditionHolds .EQ (AddWithCarry64 6#64 (~~~4#64) true).2 = false; decide +kernel) (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s == 4#64) = _; rw [e.encoded.2.1]; rfl)
    have done := other.next (z := (other.state.writeReg64 .x0 23).advancePC)
      e 44 (.moveWide .W32 .MOVZ .x0 23 0) (by decide +kernel) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    exact ⟨_, done, rfl⟩

def socketLog (s : State) (ep : UDPEndpoint) (c : Environment) :=
  [entryReceipt s ep c .startup, entryReceipt s ep c .socket]

theorem socketCall (e : Entry ep s) (bytes : StartupBytes s c) (ok : c.replies.startup = .ok 0x202) :
    ∃ r, Path s c s r (started ep) 47 53 (socketLog s ep c) (errorOf c.replies.socket) ∧
      r.readReg64 .x0 = returned c.replies none .socket := by
  obtain ⟨_, p, test, _⟩ := negotiate e bytes ok
  have branch := p.cond e .NE 252 39 false (by decide +kernel) test (by decide)
    (by change (match c.replies.startup with
      | .ok v => v != 0x202
      | .error _ => false) = false; rw [ok]; rfl)
  obtain ⟨u, selected, choice⟩ := domainChoice e branch
  have kind := selected.next (z := (u.writeReg64 .x1 2).advancePC)
    e 45 (.moveWide .W32 .MOVZ .x1 2 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have proto := kind.next (z := (kind.state.writeReg64 .x2 0).advancePC)
    e 46 (.moveWide .W32 .MOVZ .x2 0 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have args : arguments proto.state .socket = request (scratch s) ep (allocated c.replies) .socket := by
    change Call.socket ((u.readReg64 .x0).truncate 32) 2 0 = _
    rw [choice]; rfl
  exact ⟨_, Path.call .socket proto e _ args trivial (by decide), rfl⟩

theorem invalid_handle (fd : Address) :
    ConditionHolds .EQ (AddWithCarry64 fd 1 false).2 = (fd == Discv5.ShellClose.Linux.closed) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ConditionHolds, AddWithCarry64, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
    BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_eq, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (1 : Address).toNat = 1 from rfl,
    show Discv5.ShellClose.Linux.closed.toNat = 18446744073709551615 from rfl]
  have := fd.isLt
  omega

theorem socketTest (e : Entry ep s) (p : Path s c t u v 47 n effects old) :
    ∃ r, Path s c t r v 48 (n+1) effects old ∧
      ConditionHolds .EQ r.pstate = (u.readReg64 .x0 == Discv5.ShellClose.Linux.closed) ∧
      r.readReg64 .x0 = u.readReg64 .x0 := by
  let z := (u.setPState (AddWithCarry64 (u.readReg64 .x0) 1 false).2).advancePC
  have next := p.extend (z := z) e (j := 48)
    (instr := .addSubImm .W64 .ADDS .xzr .x0 1 false) (by decide +kernel) (by decide)
    rfl (v' := v) (p.work.same rfl p.work.running rfl rfl rfl rfl)
    (by change u.pc + 4#64 = _; rw [p.pc]; exact pc_step (by decide))
  exact ⟨_, next, invalid_handle _, rfl⟩

end Discv5.ShellOpen.ARM64.Windows
