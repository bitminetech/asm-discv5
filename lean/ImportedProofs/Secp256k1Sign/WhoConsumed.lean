import ImportedProofs.Secp256k1Sign.WhoEntropy
import ImportedProofs.Secp256k1Sign.WhoCacheFrame

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open SendMessage (Within Changes Generator offset_within)
open SendMessage.Layout (atOffset seed_regions cursor_inside)

set_option maxRecDepth 28000
set_option maxHeartbeats 1500000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference

variable {i : Input} {j : Nat} {m n x y t : Memory} {rc : Address} {stack : Region}
  {u : Vector UInt8 33}

/-- Up to session installation the generator cursor is the only state field
    changed. It stays advanced even when the challenge is rejected. -/
structure Consumed (i : Input) (m : Memory) : Prop where
  kept : BeforePut i i.mem m
  counter : Generator m i.layout i.send (afterKey i)

theorem Generated.consume (h : Generated i x t rc) (v : i.layout.Valid i.send)
    (valid : i.Valid) (w : waiting i = some j)
    (sub : Within stack i.layout.stack) (start : ∀ p, held i p → m.read8 p = i.mem.read8 p)
    (draw : Sample.key.Effect i (held i) stack m n)
    (gap : ∀ p, held i p → x.read8 p = n.read8 p) :
    Consumed i t ∧ (∀ pt, publicKey (ephemeral i) = some pt → rc = 0 ∧ Ready i j pt t) ∧
      (publicKey (ephemeral i) = none → rc = 4 ∧ reference i = [.advance (i.send.start + 1)]) := by
  have joined : Generated i n t rc :=
    ⟨h.1,fun p hp out => (h.2 p hp out).trans (gap p hp)⟩
  obtain ⟨kept,ok,failed⟩ := joined.material v valid w sub start draw
  have g := draw.generator v sub (entropy_start v valid start)
  have room := v.room
  have point : Within (pointArea i) i.layout.scratch :=
    offset_within (off := 13128) (n := 33) v.scratch.1 (by omega) (by decide)
  refine ⟨⟨before_drawn v kept,entropy_kept v g ?_⟩,ok,?_⟩
  · intro p seen
    have state := seen.elim ((seed_regions v).1.2 p) ((cursor_inside v).2 p)
    exact joined.2 p (.inl state) (fun hit => v.stateScratch p ⟨state,point.2 p hit⟩)
  · intro bad
    refine ⟨failed bad,?_⟩
    rw [reference,w,bad,(counters i).1]

theorem Consumed.scratch (h : Consumed i m) (v : i.layout.Valid i.send)
    {off len : Nat} (low : 232 ≤ off) (hi : off + len ≤ i.layout.scratch.bytes) (pos : 0 < len)
    (effect : Changes (held i) m n (atOffset i.layout.scratch off len).Contains) :
    Consumed i n := by
  have dst := offset_within (off := off) (n := len) v.scratch.1 hi pos
  refine ⟨h.kept.trans (before_put v low hi pos effect),entropy_kept v h.counter ?_⟩
  intro p hit
  have state := hit.elim ((seed_regions v).1.2 p) ((cursor_inside v).2 p)
  exact effect p (.inl state) (fun written => v.stateScratch p ⟨state,dst.2 p written⟩)

theorem Consumed.copies (h : Consumed i m) (v : i.layout.Valid i.send)
    (left : Move i m n (localArea i) i.layout.sourceId.base)
    (right : Move i n x (remoteArea i) (request i j)) : Consumed i x := by
  have room := v.room
  have first := h.scratch v (off := 11016) (len := 32) (by decide) (by omega) (by decide) left.rest
  exact first.scratch v (off := 11048) (len := 32) (by decide) (by omega) (by decide) right.rest

theorem Consumed.derived (h : Consumed i x) (v : i.layout.Valid i.send)
    (effect : Changes (held i) x y (keyBuffers i j).output.Contains) : Consumed i y := by
  have room := v.room
  exact h.scratch v (off := 13064) (len := 32) (by decide) (by omega) (by decide) effect

theorem Consumed.signed (h : Consumed i y) (v : i.layout.Valid i.send)
    (effect : Changes (held i) y t (atOffset i.layout.scratch 1296 64).Contains) :
    Consumed i t := by
  have room := v.room
  exact h.scratch v (off := 1296) (len := 64) (by decide) (by omega) (by decide) effect

theorem Consumed.rejected (h : Consumed i m) :
    m.read64 i.layout.cursor.base = i.send.start + 1 ∧
    ∀ p, i.layout.stateArea.Contains p → ¬i.layout.cursor.Contains p → m.read8 p = i.mem.read8 p :=
  ⟨h.counter.cursor.trans (counters i).1,h.kept.state⟩

end Discv5.OnWhoareyou
