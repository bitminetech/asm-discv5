import Proofs.Discv5ShellOpenX86_64WindowsVersion

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellOpen.Linux (allocated)

open Discv5.ShellClose.Windows (ResourceState cleanupOutcome)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellReceive.X86_64.Linux (lea load store)
variable {owner : Nat} {r : ResourceState} {old : Option UInt32}

set_option maxRecDepth 5000

theorem cleanupSelect (e : Entry g ep s) (p : Path ep s c flags t v 101 n log)
    (value : t.regs.rax.truncate 32 = c.replies.cleanup.result) :
    ∃ u, Path ep s c flags u (putCell v .life (cleanupOutcome c.replies.cleanup).encoding) 106 (n+5) log ∧
      u.regs.r14 = t.regs.r14 := by
  have test := p.test e 102
  have zero := test.move e 103 (.mov .d (.reg .rax) (.imm 0)) 5 .rax 0 rfl
    (moveImmediate _ test.work.live _ _ _ rfl)
  have unknown := zero.move e 104 (.mov .d (.reg .rcx) (.imm 3)) 5 .rcx 3 rfl
    (moveImmediate _ zero.work.live _ _ _ rfl)
  let u := moved (moved (tested t) .rax 0 5) .rcx 3 5
  let flag := (cleanupOutcome c.replies.cleanup).encoding
  have choose : step ⟨.cmov .ne .q .rax (.reg .rcx), 4⟩ u = moved u .rax flag 4 := by
    have live : u.ms = none := p.work.live
    have zf : u.flags.zf = (c.replies.cleanup.result == 0) := (test_low t).trans (by rw [value])
    have x : u.regs.rcx = 3 := rfl
    have y : u.regs.rax = 0 := rfl
    unfold moved
    simp [step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Regs.get, Cc.eval, zf, x, y, Value.trunc, Size.mask]
    unfold flag
    cases c.replies.cleanup <;> rfl
  have selected := unknown.move e 105 _ 4 .rax flag rfl choose
  have done := selected.storeCell e 106 .life .rbp 16 (.reg .rax) 4 flag rfl rfl rfl
    (by change flag &&& BitVec.allOnes 64 = _; rw [BitVec.and_allOnes])
    (congrArg (· + _) selected.work.ctx) rfl rfl rfl rfl rfl rfl
  exact ⟨_, done, rfl⟩

theorem cleanup (e : Entry g ep s) (p : Path ep s c flags t (started ep) 100 n log)
    (err : Val) (saved : t.regs.r14 = err) (fit : n + 9 ≤ 200) :
    Complete ep s c flags (dropStartup .windows c.replies err).output
      (log ++ [entryReceipt s ep c .cleanup]) := by
  have call := Path.issue .cleanup p e rfl
  have value : (Site.cleanup.finish s t c flags none).regs.rax.truncate 32 = c.replies.cleanup.result := by
    rw [Site.low]
    change (c.replies.cleanup.result.zeroExtend 64).truncate 32 = _
    cases c.replies.cleanup <;> rfl
  obtain ⟨_, done, kept⟩ := cleanupSelect e call value
  exact report e done err (kept.trans saved) (by omega) (by funext cell; cases cell <;> rfl)

theorem mismatch (e : Entry g ep s) (bytes : StartupBytes s c flags) {ver : BitVec 16}
    (reply : c.replies.startup = .ok ver) (bad : ver ≠ 0x202) :
    Complete ep s c flags (dropStartup .windows c.replies 10092).output
      [entryReceipt s ep c .startup, entryReceipt s ep c .cleanup] := by
  obtain ⟨_, p, test, saved⟩ := versionBranch e bytes reply
  have branch := p.branch e 100 .ne 277 6 true rfl
    (by rw [Cc.eval, test, decide_eq_false bad]; rfl)
    (by unfold next; simp [reply, show ver ≠ 514#16 from bad]; rfl)
  exact cleanup e branch _ saved (by decide)

theorem uncertain (e : Entry g ep s) (p : Path ep s c flags t (started ep) 95 n log)
    (fd : t.regs.r13 = (allocated c.replies).fd) (err : UInt32)
    (saved : t.regs.r14 = errorWord err) (fit : n + 4 ≤ 200) :
    Complete ep s c flags (failure (errorWord err) .socketUnknown (allocated c.replies).fd).output log := by
  have slot := p.storeCell e 96 .fd .rbp 0 (.reg .r13) 4 (allocated c.replies).fd rfl rfl rfl
    (by change t.regs.r13 &&& BitVec.allOnes 64 = _; rw [BitVec.and_allOnes, fd])
    (congrArg (· + _) p.work.ctx) rfl rfl rfl rfl rfl rfl
  have life := slot.storeCell e 97 .life .rbp 16 (.imm 2) 8 2 rfl rfl rfl rfl
    (congrArg (· + _) slot.work.ctx) rfl rfl rfl rfl rfl rfl
  have done := life.jump e 106 33 2
  exact report e done (errorWord err) saved fit (by funext cell; cases cell <;> rfl)

end Discv5.ShellOpen.X86_64.Windows
