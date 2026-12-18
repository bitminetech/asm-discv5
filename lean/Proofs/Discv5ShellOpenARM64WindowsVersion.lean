import Proofs.Discv5ShellOpenARM64WindowsReport

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt} {old : Option UInt32}

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellEndpoint (Sockaddr)

def started (ep : UDPEndpoint) : Surface := put (initial ep) .life 1

theorem loadVersion (p : Path s c t u v 36 n effects) (e : Entry ep s)
    (version : BitVec 16) (data : u.mem.read16 (scratch s).data = version) :
    Path s c t (u.writeReg64 (.gpr 9) (version.zeroExtend 64)).advancePC v 37 (n + 1) effects := by
  have aligned : u.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [p.work.stack]
    exact local_aligned e
  have loan : ReadLoan s u (u.sp + 136#64) 2 := by
    rw [p.work.stack]
    exact local_read_loan e p.work.frame (off := 136) (width := 2) (by decide)
  have step : (userProgram s.pc).evalInst (.ldr .W32 .H16 false (.gpr 9) (.Offset .sp 136)) u =
      (u.writeReg64 (.gpr 9) (version.zeroExtend 64)).advancePC := by
    change (if !u.spAligned then _ else _) = _
    rw [aligned]
    change (if !(u.mem.canRead (u.sp + 136#64) 2) then _ else _) = _
    rw [loan.2]
    change (u.writeReg64 (.gpr 9)
      ((((u.mem.read16 (u.sp + 136#64)).zeroExtend 64).truncate 32).zeroExtend 64)).advancePC = _
    have read : u.mem.read16 (u.sp + 136#64) = version := by rw [p.work.stack]; exact data
    have wide (x : BitVec 16) : ((x.zeroExtend 64).truncate 32).zeroExtend 64 = x.zeroExtend 64 := by
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
        BitVec.setWidth_setWidth (by decide : ¬(32 < 16 ∧ 32 < 64))]
    rw [read, wide]
  exact p.next e 37 _ (by decide +kernel) (by decide) step rfl rfl rfl rfl rfl rfl rfl (by decide)
    loan (congrArg (· + 136#64) p.work.stack)

theorem version_unaffected (e : Entry ep s) (u : State) :
    (u.mem.write64 (Cell.life.addr s) 1).read16 (scratch s).data = u.mem.read16 (scratch s).data := by
  have preserved (j : Nat) (fit : j < 2) :
      (u.mem.write64 (Cell.life.addr s) 1).cells ((scratch s).data + BitVec.ofNat 64 j) =
      u.mem.cells ((scratch s).data + BitVec.ofNat 64 j) := by
    apply Discv5.Bucket.ARM64.write64_outside
    rintro ⟨k, hk, eq⟩
    have inside := local_span e (off := 136) (width := 2) (by decide) j fit
    exact Cell.off_stack e .life _ inside (eq.symm ▸ Cell.within e .life hk)
  have first := preserved 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl] at first
  have second := preserved 1 (by decide)
  change (u.mem.write64 (Cell.life.addr s) 1).cells ((scratch s).data + 1#64) = u.mem.cells ((scratch s).data + 1#64) at second
  simp only [Memory.read16, Memory.read8, first, second]

theorem check_version (version : BitVec 16) :
    ConditionHolds .NE (AddWithCarry32 ((version.zeroExtend 64).truncate 32) (~~~0x202#32) true).2 =
      (version != 0x202) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ConditionHolds, AddWithCarry32, Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, ↓reduceIte]
  simp only [ne_eq, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_eq, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (~~~0x202#32).toNat = 4294966781 from rfl, show (0x202 : BitVec 16).toNat = 514 from rfl]
  have := version.isLt
  omega

theorem compare_version (e : Entry ep s) (p : Path s c t u v 37 n effects)
    (version : BitVec 16) (input : u.readReg64 (.gpr 9) = version.zeroExtend 64) :
    ∃ r, Path s c t r v 38 (n + 1) effects ∧ ConditionHolds .NE r.pstate = (version != 0x202) ∧
      r.readReg64 (.gpr 23) = u.readReg64 (.gpr 23) := by
  let test := Instr.addSubImm .W32 .SUBS .xzr (.gpr 9) 0x202 false
  let next := (u.setPState
    (AddWithCarry32 ((u.readReg .W32 (.gpr 9)).truncate 32) (~~~0x202#32) true).2).advancePC
  have cmp := p.next (z := next) e 38 test (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  refine ⟨_, cmp, ?_, rfl⟩
  change ConditionHolds .NE
    (AddWithCarry32 ((u.readReg .W32 (.gpr 9)).truncate 32) (~~~0x202#32) true).2 = _
  have read : (u.readReg .W32 (.gpr 9)).truncate 32 = (version.zeroExtend 64).truncate 32 := by
    change (((u.readReg64 (.gpr 9)).truncate 32).zeroExtend 64).truncate 32 = _
    rw [input]
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq]
  rw [read]
  exact check_version version

set_option maxHeartbeats 350000 in
theorem negotiate (e : Entry ep s) (bytes : StartupBytes s c) {version : BitVec 16}
    (ok : c.replies.startup = .ok version) :
    ∃ r, Path s c s r (started ep) 38 40 [entryReceipt s ep c .startup] ∧
      ConditionHolds .NE r.pstate = (version != 0x202) ∧ r.readReg64 (.gpr 23) = 10092 := by
  obtain ⟨u, run, value, data⟩ := startupCall e c (Linux.allocated c.replies)
  rw [returned, ok] at value
  change u.readReg32 .x0 = 0#32 at value
  have a := run.cbz e false 12 33 true (by decide +kernel)
    (by rw [value]; rfl) (by decide)
    (by change (!failed c.replies.startup) = true; rw [ok]; rfl)
  have b := a.next (z := (a.state.writeReg64 (.gpr 9) 1).advancePC)
    e 34 (.moveWide .W64 .MOVZ (.gpr 9) 1 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have d := b.store e 35 .life 1 (.gpr 9) 20 16 (by decide +kernel) rfl
    (by rw [b.work.contextAddr]; rfl) (by decide)
  have f := d.next (z := (d.state.writeReg64 (.gpr 23) 10092).advancePC)
    e 36 (.moveWide .W32 .MOVZ (.gpr 23) 10092 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have read : f.state.mem.read16 (scratch s).data = version := by
    rw [← data version bytes ok]
    exact version_unaffected e u
  have load := loadVersion f e version read
  obtain ⟨_, done, flags, kept⟩ := compare_version e load version rfl
  exact ⟨_, done, flags, kept⟩

end Discv5.ShellOpen.ARM64.Windows
