import Proofs.Discv5ShellOpenX86_64WindowsCleanup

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

abbrev stream (s : Cpu) (ep : UDPEndpoint) (c : Exchange)
    (prior : Option UInt32) (ops : List Operation) :=
  record (scratch s) ep (allocated c.replies) c prior ops

theorem closeCall (e : Entry g ep s) {err : UInt32}
    (p : Path ep s c flags t (started ep) 89 n log (some err))
    (fd : t.regs.r13 = (allocated c.replies).fd) :
    ∃ u, Path ep s c flags u (started ep) 93 (n+8)
      (log ++ [entryReceipt s ep c .lastError (some err), entryReceipt s ep c .close]) ∧
      u.regs.rax.truncate 32 = c.replies.close.result ∧
      u.regs.r13 = (allocated c.replies).fd ∧ u.regs.r14 = errorWord err := by
  have last := Path.issue .setupError p e rfl (by exact iff_of_true rfl rfl)
  have saved := last.keepError e 91 err ((Site.low .setupError).trans (error_low err))
  have handle := saved.move e 92 (.mov .q (.reg .rcx) (.reg .r13)) 3 .rcx t.regs.r13 rfl
    (moveRegister _ saved.work.live _ _ _)
  have close := Path.issue .close handle e
    (by change Call.close t.regs.r13 = _; rw [fd]; rfl)
  rw [List.append_assoc] at close
  refine ⟨_, close, ?_, fd, rfl⟩
  rw [Site.low]
  change (c.replies.close.result.zeroExtend 64).truncate 32 = _
  cases c.replies.close <;> rfl

theorem rollbackPath (e : Entry g ep s) {err : UInt32}
    (p : Path ep s c flags t (started ep) 89 n log (some err))
    (fd : t.regs.r13 = (allocated c.replies).fd) (fit : n + 19 ≤ 200) :
    Complete ep s c flags (rollback .windows c.replies (allocated c.replies) err).output
      (log ++ stream s ep c (some err) (rollbackOps c.replies)) := by
  obtain ⟨u, call, raw, kept, saved⟩ := closeCall e p fd
  have test := call.test e 94
  cases done : c.replies.close with
  | ok =>
    have branch := test.branch e 100 .e 22 2 true rfl
      (by rw [Cc.eval, test_low, raw, done]; rfl)
      (by change (if c.replies.close.result = 0 then 100 else 95 : Nat) = 100; rw [done]; rfl)
    have released := cleanup e branch (errorWord err) saved (by omega)
    rw [List.append_assoc] at released
    simp only [rollback, rollbackOps, done, winsock, Discv5.ShellClose.Windows.Completion.result,
      bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, issue]
    exact released
  | error code freed =>
    have branch := test.branch e 95 .e 22 2 false rfl
      (by rw [Cc.eval, test_low, raw, done]; rfl)
      (by change (if c.replies.close.result = 0 then 100 else 95 : Nat) = 95; rw [done]; rfl)
    have failed := uncertain e branch kept err saved (by omega)
    simp only [rollback, rollbackOps, done, winsock, Discv5.ShellClose.Windows.Completion.result]
    exact failed

def Completes (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Clobbers) (log : List Receipt)
    (plan : Plan) (ops : List Operation) : Prop :=
  Complete ep s c flags plan.output (log ++ stream s ep c none ops)

theorem continueCall {plan : Plan} {ops : List Operation} {op : Operation}
    (success : pending c.replies op = none)
    (later : Completes ep s c flags (log ++ [entryReceipt s ep c op]) plan ops) :
    Completes ep s c flags log plan (op :: ops) := by
  unfold Completes stream at *
  rw [record, success]
  rw [List.append_assoc] at later
  exact later

theorem rollbackCall {err : UInt32} {op : Operation}
    (failed : pending c.replies op = some err) (e : Entry g ep s)
    (run : Path ep s c flags t (started ep) 89 n (log ++ [entryReceipt s ep c op]) (some err))
    (fd : t.regs.r13 = (allocated c.replies).fd) (fit : n + 19 ≤ 200) :
    Completes ep s c flags log (rollback .windows c.replies (allocated c.replies) err)
      (op :: rollbackOps c.replies) := by
  have closed := rollbackPath e run fd fit
  rw [List.append_assoc] at closed
  unfold Completes stream
  rw [record, failed]
  exact closed

end Discv5.ShellOpen.X86_64.Windows
