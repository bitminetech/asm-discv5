import ImportedProofs.Discv5NodesPack.Evolution

namespace Discv5.NodesPack
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {m n : Memory}

theorem distinct_slots {j k : Nat} (v : l.Valid i) (hj : j < 256) (hk : k < 256)
    (ne : j ≠ k) : (l.slot j).Disjoint (l.slot k) := by
  have stateSize : l.stateArea.bytes = 245392 := rfl
  rcases Nat.lt_or_gt_of_ne ne with a|b
  · exact offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
  · have rev : (l.slot k).Disjoint (l.slot j) :=
      offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
    exact fun q h => rev q h.symm

def SlotValue (l : Layout) (m : Memory) (k : Nat) (s : Session) :=
  SameSlot (tableSlot m (l.slot k).base) s.slot ∧
  m.read64 ((l.slot k).base+104) = s.counter ∧
  Bytes m (l.writeKey k).base s.writeKey.toList

theorem transfer_slot {k : Nat} (v : l.Valid i) (hk : k < 256)
    (data : Reply.Before m l i) (stable : SameBytes m n (l.slot k)) :
    SlotValue l n k (i.sessions k) :=
  ⟨slot_kept stable (data.slots k hk),(stable.word 104 (Nat.le_refl 112)).trans (data.counter k hk),
    (stable.inside (d := l.writeKey k) (Layout.slot_fields v hk).2.1).initial_bytes
      (by change (i.sessions k).writeKey.toList.length ≤ 16; simp) (data.key k hk)⟩

theorem next_slot {k : Nat} (v : l.Valid i) (hk : k < 256)
    (data : Reply.Before m l i) (out : Functional l i m n) :
    SlotValue l n k ((after i).sessions k) := by
  let up := (SendMessage.reference i).update
  change SlotValue l n k (evolve up k (i.sessions k))
  have sub := Layout.slot_inside v hk
  have state := sub.trans (Layout.session_inside v)
  have keep : ∀ q, (l.slot k).Contains q → ¬updatedBytes l up q → n.read8 q = m.read8 q :=
    fun q h => out.state.other q (state.2 q h) (fun c => Layout.cursor_sessions v q ⟨c,sub.2 q h⟩)
  have changed : recorded l n up := out.state.updated
  cases e : up with
  | none =>
    rw [e] at keep
    exact transfer_slot v hk data ⟨sub.1,fun q h => keep q h id⟩
  | some u =>
    have hu := update_bound (i := i) e
    rw [e] at keep changed
    rw [evolve]
    split
    · rename_i eq
      subst k
      obtain ⟨stamp,key,seq,d1,d2,_⟩ := Layout.slot_fields v hu
      have room : (l.slot u.index).bytes = 112 := rfl
      have old : SameBytes m n (atOffset (l.slot u.index) 0 64) := by
        have head := offset_within (off := 0) (n := 64) sub.1 (by omega) (by decide)
        have before : (atOffset (l.slot u.index) 0 64).Disjoint (l.stampField u.index) :=
          offsets_apart sub.1 (by decide) (by omega) (by decide) (by decide)
        have before' : (atOffset (l.slot u.index) 0 64).Disjoint (l.sequenceField u.index) :=
          offsets_apart sub.1 (by decide) (by omega) (by decide) (by decide)
        refine ⟨head.1,fun q h => keep q (head.2 q h) ?_⟩
        exact fun w => w.elim (fun x => before q ⟨h,x⟩) (fun x => before' q ⟨h,x⟩)
      have saved : SameBytes m n (l.writeKey u.index) := by
        refine ⟨key.1,fun q h => keep q (key.2 q h) ?_⟩
        exact fun w => w.elim (fun x => d1 q ⟨x,h⟩) (fun x => d2 q ⟨h,x⟩)
      have fields := data.slots _ hu
      refine ⟨⟨changed.1,?_,?_⟩,changed.2,saved.initial_bytes ?_ (data.key _ hu)⟩
      · intro a bound
        have b := old.octet a (by change a < 64; omega)
        simp only [atOffset, BitVec.add_zero] at b
        exact b.trans (fields.id a bound)
      · intro a bound
        have b := old.octet (32+a) (by change 32+a < 64; omega)
        simp only [atOffset, BitVec.add_zero, BitVec.ofNat_add, ← BitVec.add_assoc] at b
        exact b.trans (fields.endpoint a bound)
      · change (i.sessions u.index).writeKey.toList.length ≤ 16
        simp
    · rename_i ne
      refine transfer_slot v hk data ⟨sub.1,fun q h => keep q h ?_⟩
      intro w
      apply distinct_slots v hk hu ne q
      exact ⟨h,w.elim (fun hit => (Layout.slot_fields v hu).1.2 q hit)
        (fun hit => (Layout.slot_fields v hu).2.2.1.2 q hit)⟩

end Discv5.NodesPack
