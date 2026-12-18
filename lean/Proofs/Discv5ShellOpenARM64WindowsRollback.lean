import Proofs.Discv5ShellOpenARM64WindowsAcquire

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

variable {owner : Nat} {r : ResourceState}

abbrev stream (s : State) (ep : UDPEndpoint) (c : Environment)
    (prior : Option UInt32) (ops : List Operation) :=
  record (scratch s) ep (allocated c.replies) c.toExchange prior ops

set_option maxRecDepth 4096

theorem Path.moveHandle (p : Path s c t u v i n effects) (e : Entry ep s) (j : Slot)
    (encoded : decoded i = some (.logicalShift .W64 .ORR .x0 .xzr (.gpr 22) .LSL 0))
    (adjacent : i.val * 4 + 4 = j.val * 4) :
    Path s c t (u.writeReg64 .x0 (u.readReg64 (.gpr 22))).advancePC v j (n+1) effects :=
  p.next e j _ encoded (by decide) (moved s.pc u .x0 (.gpr 22))
    rfl rfl rfl rfl rfl rfl rfl adjacent

theorem closeCall (e : Entry ep s) {err : UInt32}
    (p : Path s c t u (started ep) 90 n effects (some err))
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) :
    ∃ z, Path s c t z (started ep) 94 (n+12)
      (effects ++ [entryReceipt s ep c .lastError (some err), entryReceipt s ep c .close]) ∧
      z.readReg32 .x0 = c.replies.close.result ∧
      z.readReg64 (.gpr 22) = (allocated c.replies).fd ∧ z.readReg64 (.gpr 23) = errorWord err := by
  have last := Path.call .setupError p e (allocated c.replies) rfl trivial
    ⟨fun _ => rfl, fun _ => rfl⟩
  have saved := last.keepError e 92 err (by decide +kernel)
    ((Site.lowResult .setupError).trans (error_low err)) (by decide)
  have handle := saved.moveHandle e 93 (by decide +kernel) (by decide)
  have close := Path.call .close handle e (allocated c.replies)
    (by change Call.close (u.readReg64 (.gpr 22)) = _; rw [fd]; rfl) trivial (by decide)
  rw [List.append_assoc] at close
  refine ⟨_, close, ?_, fd, rfl⟩
  rw [Site.lowResult]
  change (c.replies.close.result.zeroExtend 64).truncate 32 = _
  cases c.replies.close <;> rfl

theorem uncertain (e : Entry ep s)
    (p : Path s c s u (started ep) 95 n effects)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd)
    (err : UInt32) (saved : u.readReg64 (.gpr 23) = errorWord err) (fit : n + 12 ≤ 220) :
    Complete ep s c (failure (errorWord err) .socketUnknown (allocated c.replies).fd).output effects 220 := by
  have slot := p.store e 96 .fd (allocated c.replies).fd (.gpr 22) 20 0
    (by decide +kernel) fd (by rw [p.work.contextAddr]; rfl) (by decide)
  have flag := slot.next (z := (slot.state.writeReg64 (.gpr 9) 2).advancePC)
    e 97 (.moveWide .W64 .MOVZ (.gpr 9) 2 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have life := flag.store e 98 .life 2 (.gpr 9) 20 16 (by decide +kernel) rfl
    (by rw [flag.work.contextAddr]; rfl) (by decide)
  have exit := life.jump e 106 32 (by decide +kernel) (by decide)
  exact report e exit (errorWord err) saved (by omega) (by funext cell; cases cell <;> rfl)

theorem rollbackPath (e : Entry ep s) {err : UInt32}
    (p : Path s c s u (started ep) 90 n effects (some err))
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) (fit : n + 30 ≤ 220) :
    Complete ep s c (rollback .windows c.replies (allocated c.replies) err).output
      (effects ++ stream s ep c (some err) (rollbackOps c.replies)) 220 := by
  obtain ⟨_, call, raw, kept, saved⟩ := closeCall e p fd
  cases done : c.replies.close with
  | ok =>
    have branch := call.cbz e false 28 101 true (by decide +kernel)
      (by rw [raw, done]; rfl) (by decide)
      (by change (c.replies.close.result == 0) = true; rw [done]; rfl)
    have released := cleanup e branch (errorWord err) saved (by omega)
    rw [List.append_assoc] at released
    simp only [rollback, rollbackOps, done, winsock, Discv5.ShellClose.Windows.Completion.result,
      bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, issue]
    exact released
  | error code freed =>
    have branch := call.cbz e false 28 95 false (by decide +kernel)
      (by rw [raw, done]; rfl) (by decide)
      (by change (c.replies.close.result == 0) = false; rw [done]; rfl)
    have failed := uncertain e branch kept err saved (by omega)
    simp only [rollback, rollbackOps, done, winsock, Discv5.ShellClose.Windows.Completion.result]
    exact failed

end Discv5.ShellOpen.ARM64.Windows
