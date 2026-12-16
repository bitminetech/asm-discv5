import ImportedProofs.Discv5SendMessage.Mutation

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)
open Layout (slot_fields slot_inside cursor_inside session_inside cursor_sessions field_state)

variable {l : Layout} {i : Input} {m n t u : Memory} {j : Nat}
    {change : Option Update} {x y : Word}

theorem edit_inside (v : l.Valid i) (bound : j < 256) {q : Address} (h : edits l j q) :
    l.sessionArea.Contains q := by
  obtain ⟨a,_,b,_⟩ := slot_fields v bound
  exact (slot_inside v bound).2 q (h.elim (a.2 q) (b.2 q))

theorem SessionChange.keeps (change : SessionChange l m n i j)
    {r : Region} (region : Within r l.stateArea)
    (free : ∀ q, r.Contains q → ¬edits l j q) : SameBytes m n r :=
  ⟨region.1,fun q h => change.other q (region.2 q h) (free q h)⟩

theorem SessionChange.key (v : l.Valid i) (bound : j < 256)
    (write : SessionChange l m n i j) : SameBytes m n (l.writeKey j) := by
  obtain ⟨_,_,_,before,afterKey,_⟩ := slot_fields v bound
  apply write.keeps (field_state v bound).2.1
  rintro q h (stamp|seq)
  · exact before q ⟨stamp,h⟩
  · exact afterKey q ⟨h,seq⟩

theorem SessionChange.generator (v : l.Valid i) (bound : j < 256)
    (write : SessionChange l m n i j) (g : Generator m l i x) : Generator n l i x := by
  obtain ⟨area,_,free⟩ := Layout.seed_regions v
  have key := write.keeps area (fun q h eq => free q ⟨h,edit_inside v bound eq⟩)
  have pos := write.keeps (cursor_inside v)
    (fun q h eq => cursor_sessions v q ⟨h,edit_inside v bound eq⟩)
  exact ⟨fun k => (key.octet k.val k.isLt).trans (g.seed k),
    (pos.first (Nat.le_refl 8)).trans g.cursor⟩

theorem SessionChange.preserved (v : l.Valid i) (bound : j < 256)
    (write : SessionChange l m n i j) (stable : SameBytes n t l.sessionArea) :
    recorded l t (some ⟨j,(i.sessions j).counter+1,i.now+1⟩) := by
  have slot := stable.inside (d := l.slot j) (slot_inside v bound)
  exact ⟨(slot.word 64 (by change 64+8 ≤ 112; decide)).trans write.stamp,
    (slot.word 104 (Nat.le_refl 112)).trans write.sequence⟩

theorem session_commit (v : l.Valid i) (hit : selected i = some j)
    (beginning : Generated l m n (i.start+1))
    (write : SessionChange l n t i j) (suffix : Generated l t u (i.start+2)) :
    StateChange l m u (reference i).next (reference i).update := by
  obtain ⟨cursor,info,_⟩ := updated i j hit
  rw [cursor,info]
  refine ⟨suffix.cursor,write.preserved v (selected_bound hit) (suffix.sessions v),?_⟩
  intro q state free other
  exact (suffix.other q state free).trans
    ((write.other q state other).trans (beginning.other q state free))

theorem probe_commit (miss : selected i = none) (changes : Generated l m t (i.start+4)) :
    StateChange l m t (reference i).next (reference i).update := by
  obtain ⟨cursor,info,_⟩ := unmatched i miss
  rw [cursor,info]
  exact changes.initial

theorem StateChange.preserved (v : l.Valid i)
    (change : StateChange l m n (reference i).next (reference i).update)
    (same : SameBytes n t l.stateArea) :
    StateChange l m t (reference i).next (reference i).update := by
  have word := same.inside (d := l.cursor) (cursor_inside v)
  refine ⟨(word.first (Nat.le_refl 8)).trans change.cursor,?_,
    fun q h c e => (same.byte q h).trans (change.other q h c e)⟩
  have info := change.updated
  cases found : selected i with
  | none =>
    rw [(unmatched i found).2.1]
    exact trivial
  | some k =>
    rw [(SendMessage.updated i k found).2.1] at info ⊢
    have inside := (slot_inside v (selected_bound found)).trans (session_inside v)
    have slot := same.inside (d := l.slot k) inside
    exact ⟨(slot.word 64 (by change 64+8 ≤ 112; decide)).trans info.1,
      (slot.word 104 (Nat.le_refl 112)).trans info.2⟩

end Discv5.SendMessage
