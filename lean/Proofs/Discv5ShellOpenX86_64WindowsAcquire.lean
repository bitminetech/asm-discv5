import Proofs.Discv5ShellOpenX86_64WindowsDomain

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

theorem denied (e : Entry g ep s) (bytes : StartupBytes s c flags)
    (version : c.replies.startup = .ok 0x202) {err : UInt32} (reply : c.replies.socket = .error err) :
    Complete ep s c flags (dropStartup .windows c.replies (errorWord err)).output
      (socketLog s ep c ++ [entryReceipt s ep c .lastError (some err), entryReceipt s ep c .cleanup]) := by
  obtain ⟨u, p, raw⟩ := socketCall e bytes version
  rw [reply] at p
  rw [returned, reply] at raw
  have test := p.compare e 47 (-1) 4 rfl
  have fail := test.branch e 98 .e 229 6 true rfl
    (by rw [Cc.eval, comparedZero, raw]; rfl)
    (by change (if failed c.replies.socket then 98 else 48 : Nat) = 98; rw [reply]; rfl)
  have last := Path.issue (old := some err) .socketError fail e rfl (by exact iff_of_true rfl rfl)
  have saved := last.keepError e 100 err ((Site.low .socketError).trans (error_low err))
  exact cleanup e saved (errorWord err) rfl (by decide)

theorem acquired (e : Entry g ep s) (env : Ready .windows ep owner r c.replies)
    (bytes : StartupBytes s c flags) (version : c.replies.startup = .ok 0x202)
    {h : Socket} (reply : c.replies.socket = .ok h) :
    ∃ u, Path ep s c flags u (started ep) (if family ep = 6 then 51 else 60) 43 (socketLog s ep c) ∧
      u.regs.r13 = (allocated c.replies).fd := by
  obtain ⟨u, p, raw⟩ := socketCall e bytes version
  rw [reply] at p
  rw [returned, reply] at raw
  have valid := env.socket
  rw [reply] at valid
  have test := p.compare e 47 (-1) 4 rfl
  have pass := test.branch e 48 .e 229 6 false rfl
    (by rw [Cc.eval, comparedZero, raw]; exact decide_eq_false valid.1)
    (by change (if failed c.replies.socket then 98 else 48 : Nat) = 48; rw [reply]; rfl)
  have keep := pass.move e 49 (.mov .q (.reg .r13) (.reg .rax)) 3 .r13 u.regs.rax rfl
    (moveRegister _ pass.work.live _ _ _)
  obtain ⟨_, path, handle⟩ := familyBranch e keep
  refine ⟨_, path, handle.trans ?_⟩
  rw [allocated, reply]
  exact raw

end Discv5.ShellOpen.X86_64.Windows
