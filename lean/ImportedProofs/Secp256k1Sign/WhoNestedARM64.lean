import ImportedProofs.Secp256k1Sign.WhoBoundARM64
import ImportedProofs.Secp256k1Sign.WhoResidentARM64

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64
open Crypto.Poly1305.ARM64 (run_append)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {s t u v : State} {layout : LinkLayout} {h : Resources layout s} {k : Resources layout t}

private theorem Success.replace_expansion (y : Success h u) {xs}
    (ex : Expansion ((y.expandReady.dispatch h.geometry layout).invocation
      h.geometry h.grants h.hash) v xs) :
    ∃ z : Success h u, z.expandEvents = xs := by
  obtain ⟨count, active, published, leaving, completed⟩ :=
    (y.expandReady.dispatch h.geometry layout).complete h.geometry h.grants h.hash
      h.toAdmitted y.expandReady.answer ex
  exact ⟨{ y with
    final := v
    expandEvents := xs
    expandRun := ex
    count := count
    active := active
    published := published
    leaving := leaving
    completed := completed }, rfl⟩

private theorem Success.same_events (l : Success h u) (r : Success k v) (p : Public s t)
    (ex : l.expandEvents = r.expandEvents) : l.events = r.events := by
  obtain ⟨salt, label, ids⟩ := l.copies_public r p
  have resume (piece : Piece) : resumePC piece s = resumePC piece t := by unfold resumePC; rw [p.pc]
  rw [Success.events, Success.events, salt, label, ids, p.frame, resume, resume, resume,
    p.setup layout .salt l.saltMove.moved.stage r.saltMove.moved.stage,
    p.setup layout .extract l.extractReady.stage r.extractReady.stage,
    l.extract_public r p, p.setup layout .label l.labelMove.moved.stage r.labelMove.moved.stage,
    p.setup layout .ids l.idMove.moved.stage r.idMove.moved.stage,
    p.setup layout .expand l.expandReady.stage r.expandReady.stage, ex,
    l.ending_public r p]

theorem Resources.embedded_pair (h : Resources layout s) (k : Resources layout t)
    (p : Public s t) :
    ∃ (x y : State) (l : Sequence h x) (r : Sequence k y), l.events = r.events := by
  obtain ⟨_, ⟨l⟩⟩ := h.sequence
  obtain ⟨_, ⟨r⟩⟩ := k.sequence
  obtain ⟨initial, status⟩ := l.publicECDH r p
  have start := p.start h k
  have same := p.branch (h.toAdmitted.resume l.ecdh) (k.toAdmitted.resume r.ecdh) status
  by_cases ok : ecdhStatus (inputs s) = 0
  · obtain ⟨a⟩ := h.success l.ecdh ok
    obtain ⟨b⟩ := k.success r.ecdh (status.symm.trans ok)
    obtain ⟨_, _, _, ex, ey⟩ := a.bounded_pair b p
    obtain ⟨m, left⟩ := a.replace_expansion ex
    obtain ⟨n, right⟩ := b.replace_expansion ey
    refine ⟨_, _, ⟨_, _, l.ecdh, .publish m rfl⟩, ⟨_, _, r.ecdh, .publish n rfl⟩, ?_⟩
    simp only [Sequence.events, Route.events, start, initial, same,
      m.same_events n p (left.trans right.symm)]
  · have bad : ecdhStatus (inputs t) ≠ 0 := fun e => ok (status.trans e)
    obtain ⟨x, done⟩ := h.toAdmitted.reject l.ecdh ok
    obtain ⟨y, done'⟩ := k.toAdmitted.reject r.ecdh bad
    have exitTrace := p.leave x y
      (h.grants.exit h.geometry x.stack (h.opened.progress (t := l.returned) l.ecdh))
      (k.grants.exit k.geometry y.stack (k.opened.progress (t := r.returned) r.ecdh))
    refine ⟨_, _, ⟨_, _, l.ecdh, .reject ok x done rfl⟩, ⟨_, _, r.ecdh, .reject bad y done' rfl⟩, ?_⟩
    simp only [Sequence.events, Route.events, start, initial, same, exitTrace]

end Discv5.DeriveKeys.ARM64
