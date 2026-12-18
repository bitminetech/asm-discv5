import ImportedProofs.Discv5OnMessagePacket.Ingress

namespace Discv5.OnMessagePacket
open SendMessage (Layout Within WordEffect offsets_apart offset_within disjoint_flip)
open SendMessage.Layout (atOffset slot_inside slot_fields field_state session_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)

/-- The inbound timestamp changes before handling a message, including
    messages subsequently rejected by the RLP parser. -/
def refreshed (d : SendMessage.Input) (j : Nat) : SendMessage.Input :=
  {d with sessions := fun k =>
    {d.sessions k with slot := {(d.sessions k).slot with
      marker := if k = j then d.now+1 else (d.sessions k).slot.marker}}}

variable {l : Layout} {j k : Nat} {d : SendMessage.Input} {m n : Memory}

theorem refreshed_valid (v : l.Valid d) (j : Nat) : l.Valid (refreshed d j) :=
  ⟨v.state,v.scratch,v.actions,v.room,v.scratchFits,v.queue,v.aligned,v.capacity,
    v.capacityFits,v.stateScratch,v.stateActions,v.scratchActions,v.stackState,v.stackScratch,
    v.stackActions,v.stackRoom,v.stackTop,v.stackAlign,v.message⟩

structure Stamped (l : Layout) (d : SendMessage.Input) (j : Nat) (m n : Memory) : Prop where
  stamp : n.read64 ((l.slot j).base+64) = d.now+1
  other : ∀ q, l.stateArea.Contains q → ¬(l.stampField j).Contains q → n.read8 q = m.read8 q
  work : SameBytes m n l.scratch
  queue : SameBytes m n l.actions
  saved : SameBytes m n (saves l)

theorem stamped (v : l.Valid d) (hj : j < 256)
    (effect : WordEffect (Retained l) m n ((l.slot j).base+64) (d.now+1)) : Stamped l d j m n := by
  have inside := (field_state v hj).1
  have same := effect.footprint (r := l.stampField j)
    (fun k hk => caller_region_contains_offset _ inside.1 k hk)
  exact ⟨effect.valueAt,fun q h => same q (.inl (.inr (.inr h))),
    ⟨v.scratch.1,fun q h => same q (.inl (.inl h))
      (fun slot => v.stateScratch q ⟨inside.2 _ slot,h⟩)⟩,
    ⟨v.actions.1,fun q h => same q (.inl (.inr (.inl h)))
      (fun slot => v.stateActions q ⟨inside.2 _ slot,h⟩)⟩,
    ⟨(saves_inside v).1,fun q h => same q (.inr h)
      (fun slot => saves_private v h (.inr (.inr (inside.2 _ slot))))⟩⟩

theorem sessions_apart (v : l.Valid d) (hj : j < 256) (hk : k < 256) (ne : k ≠ j) :
    (l.slot k).Disjoint (l.slot j) := by
  have len : l.stateArea.bytes = 245392 := rfl
  rcases Nat.lt_or_gt_of_ne ne with low|high
  · exact offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
  · exact disjoint_flip (offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide))

theorem Stamped.agree {r : Region} (change : Stamped l d j m n) (sub : Within r l.stateArea)
    (away : (l.stampField j).Disjoint r) : SameBytes m n r :=
  ⟨sub.1,fun q h => change.other q (sub.2 _ h) (fun hit => away q ⟨hit,h⟩)⟩

theorem Stamped.fields (v : l.Valid d) (hj : j < 256) (change : Stamped l d j m n)
    (hk : k < 256) :
    SameBytes m n (atOffset (l.slot k) 0 64) ∧ SameBytes m n (l.writeKey k) ∧
    SameBytes m n (l.sequenceField k) ∧
    (k ≠ j → SameBytes m n (l.stampField k)) := by
  have owner := (slot_inside v hk).trans (session_inside v)
  have id : Within (atOffset (l.slot k) 0 64) (l.slot k) :=
    offset_within owner.1 (by change 0+64 ≤ 112; decide) (by decide)
  obtain ⟨stamp,key,count,sep,_,other⟩ := slot_fields v hk
  by_cases eq : k = j
  · subst k
    have diff : (atOffset (l.slot j) 0 64).Disjoint (l.stampField j) :=
      offsets_apart owner.1 (by decide) (by change 64+8 ≤ 112; decide) (by decide) (by decide)
    exact ⟨change.agree (id.trans owner) (disjoint_flip diff),change.agree (key.trans owner) sep,
      change.agree (count.trans owner) other,fun h => False.elim (h rfl)⟩
  · have apart := (slot_fields v hj).1.left (disjoint_flip (sessions_apart v hj hk eq))
    have same := change.agree owner apart
    exact ⟨same.inside id,same.inside key,same.inside count,fun _ => same.inside stamp⟩

end Discv5.OnMessagePacket
