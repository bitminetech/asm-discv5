import Proofs.Discv5ShellOpenARM64WindowsNative

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt} {old : Option UInt32}

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellEndpoint (Sockaddr)

theorem enter (e : Entry ep s) (native : Environment) :
    ∃ r, Path s native s r (initial ep) 22 22 ∧ r.readReg64 (.gpr 9) = (family ep).toBitVec := by
  obtain ⟨tr, replay, len⟩ := parked_entry (native := native) e
  have pc : (parkedEvent s).pc = pcAt s.pc 9 := by
    change s.pc + 20#64 + 4#64 + 4#64 + 4#64 + 4#64 = s.pc + 36#64
    simp only [BitVec.add_assoc]
    rfl
  have start : Path s native s (parkedEvent s) (inspect s (parkedEvent s)) 9 9 :=
    ⟨parked_working e, pc, tr, replay, Nat.le_of_eq len⟩
  exact prepare start e

theorem validateFamily (e : Entry ep s) (p : Path s c t u v 22 n effects)
    (tag : u.readReg64 (.gpr 9) = (family ep).toBitVec) :
    ∃ r, Path s c t r v 27 (n + 5) effects := by
  have a20 := p.next (z := (p.state.writeReg64 (.gpr 23) 10047).advancePC)
    e 23 (.moveWide .W64 .MOVZ (.gpr 23) 10047 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have test := a20.cmp e 24 (family ep).toBitVec 4 (by decide +kernel) tag (by decide)
  cases ep with
  | ipv4 _ _ =>
    have done := test.cond e .EQ 12 27 true (by decide +kernel)
      (by change ConditionHolds .EQ (AddWithCarry64 4#64 (~~~4#64) true).2 = true; decide +kernel) (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s == 4#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, done.weaken (by omega)⟩
  | ipv6 _ _ =>
    have other := test.cond e .EQ 12 25 false (by decide +kernel)
      (by change ConditionHolds .EQ (AddWithCarry64 6#64 (~~~4#64) true).2 = false; decide +kernel) (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s == 4#64) = _; rw [e.encoded.2.1]; rfl)
    have last := other.cmp e 26 6 6 (by decide +kernel) tag (by decide)
    have done := last.cond e .NE 320 27 false (by decide +kernel)
      (by change ConditionHolds .NE (AddWithCarry64 6#64 (~~~6#64) true).2 = false; decide +kernel) (by decide)
      (by change (Discv5.ShellSockaddr.ARM64.tag s != 6#64) = _; rw [e.encoded.2.1]; rfl)
    exact ⟨_, done⟩

theorem startupCall (e : Entry ep s) (c : Environment) (h : Socket) :
    ∃ u, Path s c s u (initial ep) 30 34 [receipt (scratch s) ep h c.toExchange none .startup] ∧
      u.readReg32 .x0 = (returned c.replies none .startup).truncate 32 ∧
      (∀ version, StartupBytes s c → c.replies.startup = .ok version →
        u.mem.read16 (scratch s).data = version) := by
  obtain ⟨_, init, tag⟩ := enter e c
  obtain ⟨_, p⟩ := validateFamily e init tag
  have version := p.next (z := (p.state.writeReg64 .x0 0x202).advancePC)
    e 28 (.moveWide .W32 .MOVZ .x0 0x202 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have step := Discv5.Bucket.ARM64.add_imm s.pc version.state .x1 .sp 136
  have data := version.next (z := (version.state.writeReg64 .x1 (version.state.sp + 136)).advancePC)
    e 29 (.addSubImm .W64 .ADD .x1 .sp 136 false) (by decide +kernel) (by decide)
    step rfl rfl rfl rfl rfl rfl rfl (by decide)
  have ptr : data.state.readReg64 .x1 = (scratch s).data :=
    congrArg (· + 136) version.work.stack
  have args : arguments data.state .startup = request (scratch s) ep h .startup := by
    simp only [arguments, ptr]; rfl
  have loan : NativeLoan s data.state .startup := by
    change WriteLoan s data.state (data.state.readReg64 .x1) 408
    rw [ptr]
    exact local_write_loan e data.work.frame (off := 136) (width := 408) (by decide)
  have run := Path.call .startup data e h args loan (by decide)
  refine ⟨_, run, Site.lowResult .startup, ?_⟩
  intro v available success
  rw [Site.memory]
  change (applyWrites data.state.mem (writes c.toExchange (arguments data.state .startup))).read16 _ = _
  rw [args]
  exact available v success _

theorem Path.cbz (p : Path s c t u v i n effects old) (e : Entry ep s)
    (nonzero : Bool) (jump : Address) (j : Slot) (take : Bool)
    (encoding : decoded i = some (.cbz .W32 nonzero .x0 jump))
    (holds : ((u.readReg32 .x0 == 0) != nonzero) = take)
    (offset : BitVec.ofNat 64 (i.val * 4) + (if take then jump else 4#64) =
      BitVec.ofNat 64 (j.val * 4)) (publicChoice : branchTaken (layout s) c.replies i = take) :
    Path s c t (u.setPC (pcAt s.pc j)) v j (n+1) effects old := by
  have step : (userProgram s.pc).evalInst (.cbz .W32 nonzero .x0 jump) u = u.setPC (pcAt s.pc j) := by
    have target : u.pc + (if take then jump else 4#64) = pcAt s.pc j := by
      rw [p.pc, pcAt, BitVec.add_assoc, offset]; rfl
    have wide (x : BitVec 32) : (x.zeroExtend 64 == 0#64) = (x == 0#32) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.zeroExtend, BitVec.toNat_setWidth_of_le
        (by decide : 32 ≤ 64)]
      rfl
    have eval : (userProgram s.pc).evalInst (.cbz .W32 nonzero .x0 jump) u =
        if ((((u.readReg64 .x0).truncate 32).zeroExtend 64) == 0#64) != nonzero then
          u.setPC (u.pc + jump) else u.advancePC := by
        cases nonzero
        · rw [show ∀ b : Bool, (b != false) = b by decide]
          rfl
        · rfl
    rw [eval]
    change (((u.readReg64 .x0).truncate 32 == 0#32) != nonzero) = take at holds
    rw [wide, holds, ← target]
    cases take <;> rfl
  exact p.extend e encoding (by intro bad; cases bad) step
    (p.work.same rfl p.work.running rfl rfl rfl rfl) rfl (progress := by
      change pcAt s.pc j = u.pc + (if branchTaken (layout s) c.replies i then jump else 4#64)
      rw [publicChoice, p.pc, pcAt, pcAt, BitVec.add_assoc, offset])

end Discv5.ShellOpen.ARM64.Windows
