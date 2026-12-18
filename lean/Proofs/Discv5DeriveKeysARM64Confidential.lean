import Proofs.Discv5DeriveKeysARM64ClosingPublic

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64
open Crypto.Poly1305.ARM64 (run_append)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {s t u v : State} {layout : LinkLayout} {h : Resources layout s} {k : Resources layout t}

theorem Success.events_public (l : Success h u) (r : Success k v) (p : Public s t)
    (a : Wrapper layout s) (b : Wrapper layout t) : l.events = r.events := by
  obtain ⟨salt, label, ids⟩ := l.copies_public r p
  have resume (piece : Piece) : resumePC piece s = resumePC piece t := by unfold resumePC; rw [p.pc]
  rw [Success.events, Success.events, salt, label, ids, p.frame, resume, resume, resume,
    p.setup layout .salt l.saltMove.moved.stage r.saltMove.moved.stage,
    p.setup layout .extract l.extractReady.stage r.extractReady.stage,
    l.extract_public r p, p.setup layout .label l.labelMove.moved.stage r.labelMove.moved.stage,
    p.setup layout .ids l.idMove.moved.stage r.idMove.moved.stage,
    p.setup layout .expand l.expandReady.stage r.expandReady.stage, l.expand_public r p a b,
    l.ending_public r p]

theorem Sequence.events_public (l : Sequence h u) (r : Sequence k v) (p : Public s t)
    (a : Wrapper layout s) (b : Wrapper layout t) : l.events = r.events := by
  obtain ⟨initial, status⟩ := l.publicECDH r p
  rw [Sequence.events, Sequence.events, p.start h k, initial,
    p.branch (h.toAdmitted.resume l.ecdh) (k.toAdmitted.resume r.ecdh) status]
  congr 1
  cases l.route with
  | reject bad left _ _ =>
    cases r.route with
    | publish y _ => exact (bad (status.trans y.scalarOK)).elim
    | reject _ right _ _ =>
      exact p.leave left right
        (h.grants.exit h.geometry left.stack (h.opened.progress (t := l.returned) l.ecdh))
        (k.grants.exit k.geometry right.stack (k.opened.progress (t := r.returned) r.ecdh))
  | publish x _ =>
    cases r.route with
    | reject bad _ _ _ => exact (bad (status.symm.trans x.scalarOK)).elim
    | publish y _ => exact x.events_public y p a b

theorem Sequence.all_traces (l : Sequence h u) (w : Wrapper layout s)
    {actual : State} {xs : List InstructionObservation}
    (run : FetchedTrace (program s.pc layout) s xs actual)
    (pc : actual.pc = s.readReg64 .lr) : xs = l.events ∧ actual = u :=
  run.firstReturn_trace_unique pc (run.before w.external) (l.native w)
    l.completed.pc ((l.native w).before w.external)

end Discv5.DeriveKeys.ARM64
