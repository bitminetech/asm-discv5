import Proofs.Discv5DeriveKeysX86_64Limit

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

open Crypto.X86_64 (Environment platformState ReportedAccess)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority LinkedExecution)
open Crypto.X86_64.FieldReplay (fetch)
open Discv5.Imported.Secp256k1ECDH.X86_64 (familyAt key_fetch_unique)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Copy.X86_64 (Observation observe)

variable {b : BorrowScope} {env : Environment b} {tick : Nat}

variable {d : Authority} {h : Resources layout s a} {k : Resources layout t d}

theorem failure_public (p : Public s t) (l : AfterECDH s u) (r : AfterECDH t v)
    (a : Admitted layout s a) (b : Admitted layout t d)
    (fail : ecdhStatus (inputs s) ≠ 0) (bad : ecdhStatus (inputs t) ≠ 0)
    (one : ReadyToLeave s (statusRoute u)) (two : ReadyToLeave t (statusRoute v))
    (done : Completed s (rejection u)) (last : Completed t (rejection v)) :
    failureTrace u = failureTrace v := by
  rw [failureTrace, failureTrace, branch_public p l r, leave_public layout p one two done last]
  have same : (execute statusBranch u).rip = (execute statusBranch v).rip := by
    rw [l.branch a.branch, r.branch b.branch, if_neg fail, if_neg bad]
    exact congrArg (· + 434#64) p.pc
  have eq : parentTrace statusFallback (execute statusBranch u) =
      parentTrace statusFallback (execute statusBranch v) := by
    change [((execute statusBranch u).rip, invalidStatus, [])] =
      [((execute statusBranch v).rip, invalidStatus, [])]
    rw [same]
  rw [eq]

theorem Success.finish_public (l : Success h u) (r : Success k v) (p : Public s t) :
    finishTrace l.final = finishTrace r.final := by
  have eq : l.final.rip = r.final.rip := by rw [l.finalPC, r.finalPC, p.pc]
  have put : parentTrace publishCode l.final = parentTrace publishCode r.final := by
    apply accesses_public (publish_checked layout) eq l.published.live r.published.live
    rw [publish_accesses _ l.active.live, publish_accesses _ r.active.live, l.active.stack,
      r.active.stack, p.frame, l.active.destination, r.active.destination, p.pointers]
  have skip : parentTrace successJump (written l.final) = parentTrace successJump (written r.final) := by
    change [((written l.final).rip, skipInvalid, [])] = [((written r.final).rip, skipInvalid, [])]
    rw [l.published.pc, r.published.pc, eq]
  rw [finishTrace, finishTrace, put, skip, leave_public layout p l.leaving r.leaving l.completed r.completed]

theorem Success.events_public (l : Success h u) (r : Success k v) (p : Public s t)
    {left right : List Event} (first : AtReturn layout s u a left)
    (second : AtReturn layout t v d right) : l.events = r.events := by
  obtain ⟨salt, label, ids⟩ := l.copies_public r p
  obtain ⟨ls, lp, _⟩ := h.toAdmitted.accept first l.scalarOK h.direction
  obtain ⟨rs, rp, _⟩ := k.toAdmitted.accept second r.scalarOK k.direction
  have branch := branch_public p (h.toAdmitted.resume first).toAfterECDH (k.toAdmitted.resume second).toAfterECDH
  rw [Success.events, Success.events, branch, salt, l.extract_public r p, label, ids,
    l.expand_public r p, l.finish_public r p,
    dispatch_public layout .salt p ls rs (by rw [lp, rp, p.pc]),
    dispatch_public layout .extract p l.extractReady.source r.extractReady.source
      (by rw [l.saltMove.moved.done.pc, r.saltMove.moved.done.pc, p.pc]),
    dispatch_public layout .label p l.derived.active r.derived.active
      (by rw [l.derived.pc, r.derived.pc, p.pc]),
    dispatch_public layout .ids p l.labelMove.moved.done.active r.labelMove.moved.done.active
      (by rw [l.labelMove.moved.done.pc, r.labelMove.moved.done.pc, p.pc]),
    dispatch_public layout .expand p l.expandReady.source r.expandReady.source
      (by rw [l.idMove.moved.done.pc, r.idMove.moved.done.pc, p.pc])]

theorem Sequence.events_public (l : Sequence h u) (r : Sequence k v) (p : Public s t) :
    l.events = r.events := by
  obtain ⟨initial, status⟩ := l.publicECDH r p
  rw [Sequence.events, Sequence.events, front_public layout p h.live k.live, initial]
  congr 1
  cases l.route with
  | reject bad left done _ =>
    cases r.route with
    | publish y _ => exact (bad (status.trans y.scalarOK)).elim
    | reject fail right last _ =>
      exact congrArg linkedTrace (failure_public p (h.toAdmitted.resume l.ecdh).toAfterECDH
        (k.toAdmitted.resume r.ecdh).toAfterECDH h.toAdmitted k.toAdmitted bad fail left right done last)
  | publish x _ =>
    cases r.route with
    | reject bad _ _ _ => exact (bad (status.symm.trans x.scalarOK)).elim
    | publish y _ => exact x.events_public y p l.ecdh r.ecdh

end Discv5.DeriveKeys.X86_64
