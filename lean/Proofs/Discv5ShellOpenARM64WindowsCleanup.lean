import Proofs.Discv5ShellOpenARM64WindowsVersion

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt} {old : Option UInt32}

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellEndpoint (Sockaddr)

open Discv5.ShellClose.Windows (Completion cleanupOutcome)

theorem cleanupTest (u : State) (reply : Completion) (value : u.readReg32 .x0 = reply.result) :
    ConditionHolds .EQ (AddWithCarry32 ((u.readReg .W32 .x0).truncate 32) (~~~0#32) true).2 =
      (reply.result == 0) := by
  change ConditionHolds .EQ (AddWithCarry32
    ((u.readReg32 .x0).zeroExtend 64 |>.truncate 32) (~~~0#32) true).2 = _
  rw [value]
  generalize reply.result = val
  unfold ConditionHolds AddWithCarry32
  bv_decide

theorem cleanupSelect (e : Entry ep s) (p : Path s c t u v 102 n effects)
    (value : u.readReg32 .x0 = c.replies.cleanup.result) :
    ∃ r, Path s c t r (put v .life (cleanupOutcome c.replies.cleanup).encoding) 106 (n+4) effects ∧
      r.readReg64 (.gpr 23) = u.readReg64 (.gpr 23) := by
  let ps := (AddWithCarry32 ((u.readReg .W32 .x0).truncate 32) (~~~0#32) true).2
  have cmp := p.next (z := (u.setPState ps).advancePC)
    e 103 (.addSubImm .W32 .SUBS .xzr .x0 0 false) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have mov := cmp.next (z := (cmp.state.writeReg64 (.gpr 9) 3).advancePC)
    e 104 (.moveWide .W64 .MOVZ (.gpr 9) 3 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  let instr := Instr.condSelect .W64 .CSEL (.gpr 9) .xzr (.gpr 9) .EQ
  let flag := (cleanupOutcome c.replies.cleanup).encoding
  have choose : (userProgram s.pc).evalInst instr mov.state =
      (mov.state.writeReg64 (.gpr 9) flag).advancePC := by
    change (mov.state.writeReg64 (.gpr 9) (if ConditionHolds .EQ ps then 0 else 3)).advancePC = _
    have state : (if ConditionHolds .EQ ps then (0 : Address) else 3) = flag := by
      rw [show ConditionHolds .EQ ps = _ from cleanupTest u c.replies.cleanup value]
      unfold flag
      cases c.replies.cleanup <;> rfl
    rw [state]
  have select := mov.next e 105 instr (by decide +kernel) (by decide)
    choose rfl rfl rfl rfl rfl rfl rfl (by decide)
  have publish := select.store e 106 .life flag (.gpr 9) 20 16 (by decide +kernel)
    rfl (by rw [select.work.contextAddr]; rfl) (by decide)
  exact ⟨_, publish, rfl⟩

theorem cleanup (e : Entry ep s) (p : Path s c s u (started ep) 101 n effects)
    (err : Address) (saved : u.readReg64 (.gpr 23) = err) (bound : n + 17 ≤ 220) :
    Complete ep s c (dropStartup .windows c.replies err).output
      (effects ++ [entryReceipt s ep c .cleanup]) 220 := by
  have call := Path.call .cleanup p e (Linux.allocated c.replies) rfl trivial (by decide)
  have result : (Site.cleanup.finish s u c none).readReg32 .x0 = c.replies.cleanup.result := by
    rw [Site.lowResult]
    change (c.replies.cleanup.result.zeroExtend 64).truncate 32 = _
    cases c.replies.cleanup <;> rfl
  obtain ⟨_, done, kept⟩ := cleanupSelect e call result
  exact report e done err (kept.trans saved) (by omega) (by funext cell; cases cell <;> rfl)

theorem mismatch (e : Entry ep s) (bytes : StartupBytes s c) {version : BitVec 16}
    (ok : c.replies.startup = .ok version) (bad : version ≠ 0x202) :
    Complete ep s c (dropStartup .windows c.replies 10092).output
      [entryReceipt s ep c .startup, entryReceipt s ep c .cleanup] 220 := by
  obtain ⟨_, p, test, saved⟩ := negotiate e bytes ok
  have ne : (version != 0x202) = true := bne_iff_ne.mpr bad
  have branch := p.cond e .NE 252 101 true (by decide +kernel) (test.trans ne) (by decide)
    (by simp only [branchTaken, ok]; exact ne)
  exact cleanup e branch 10092 saved (by decide)

end Discv5.ShellOpen.ARM64.Windows
