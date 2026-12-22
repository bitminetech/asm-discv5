import ImportedProofs.Secp256k1Sign.WhoConsumed

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open Discv5.SendMessage (Within)

set_option maxHeartbeats 1600000
set_option maxRecDepth 28000
attribute [local irreducible] publicKey ephemeral

variable {i k : Input} {j : Nat} {m n a b : Memory} {r : Region} {rc : Address}

def Selected (i : Input) (j : Nat) (m : Memory) (rc : Address) : Prop :=
  Consumed i m ∧ (∀ pt, publicKey (ephemeral i) = some pt → rc = 0 ∧ Ready i j pt m) ∧
    (publicKey (ephemeral i) = none → rc = 4 ∧ reference i = [.advance (i.send.start + 1)])

theorem Selected.of_draw (h : Generated i a b rc) (v : i.layout.Valid i.send)
    (valid : i.Valid) (w : waiting i = some j)
    (sub : Within r i.layout.stack) (start : ∀ p, held i p → m.read8 p = i.mem.read8 p)
    (draw : Sample.key.Effect i (held i) r m n)
    (gap : ∀ p, held i p → a.read8 p = n.read8 p) : Selected i j b rc :=
  h.consume v valid w sub start draw gap

theorem Selected.pair {other} (l : Selected i j m rc) (r : Selected k j n other)
    (pub : ControlPublic i k) (w : waiting i = some j) :
    rc = other ∧ ((rc = 4 ∧ reference i = [.advance (i.send.start + 1)] ∧
      reference k = [.advance (k.send.start + 1)]) ∨
      ∃ u v, publicKey (ephemeral i) = some u ∧ publicKey (ephemeral k) = some v ∧
        rc = 0 ∧ Ready i j u m ∧ Ready k j v n) := by
  have same := pub.drawn j w
  cases a : publicKey (ephemeral i) with
  | none =>
    have c : publicKey (ephemeral k) = none := by
      cases b : publicKey (ephemeral k) with
      | none => rfl
      | some _ => rw [a,b] at same; contradiction
    obtain ⟨x,one⟩ := l.2.2 a
    obtain ⟨y,two⟩ := r.2.2 c
    exact ⟨x.trans y.symm,.inl ⟨x,one,two⟩⟩
  | some u =>
    cases b : publicKey (ephemeral k) with
    | none => rw [a,b] at same; contradiction
    | some v =>
      obtain ⟨x,one⟩ := l.2.1 u a
      obtain ⟨y,two⟩ := r.2.1 v b
      exact ⟨x.trans y.symm,.inr ⟨u,v,rfl,rfl,x,one,two⟩⟩

end Discv5.OnWhoareyou
