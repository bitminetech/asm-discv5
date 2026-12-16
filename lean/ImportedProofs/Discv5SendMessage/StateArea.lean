import ImportedProofs.Discv5SendMessage.Write

namespace Discv5.SendMessage.Layout
open Crypto.Baseline (Address Region)

variable {l : Layout} {i : Input} {j : Nat}

def stampField (l : Layout) (j : Nat) := atOffset (l.slot j) 64 8
def sequenceField (l : Layout) (j : Nat) := atOffset (l.slot j) 104 8
def sessionArea (l : Layout) := atOffset l.stateArea 200112 (112*256)

theorem slot_key (l : Layout) (j : Nat) : l.writeKey j = atOffset (l.slot j) 72 16 := by
  unfold writeKey slot atOffset
  simp only [BitVec.add_assoc,← BitVec.ofNat_add]

theorem cursor_base (l : Layout) : l.cursor.base = l.state + 144 := rfl

variable (v : l.Valid i)
include v

theorem cursor_inside : Within l.cursor l.stateArea :=
  offset_within v.state.1 (by change 144 + 8 ≤ 245392; decide) (by decide)

theorem session_inside : Within l.sessionArea l.stateArea :=
  offset_within v.state.1 (by change 200112 + 112*256 ≤ 245392; decide) (by decide)

theorem slot_inside (bound : j < 256) : Within (l.slot j) l.sessionArea := by
  have sub := offset_within (session_inside v).1 (off := 112*j) (n := 112)
    (by change 112*j + 112 ≤ 112*256; omega) (by decide)
  have eq : atOffset l.sessionArea (112*j) 112 = l.slot j := by
    simp only [atOffset,sessionArea,slot,BitVec.add_assoc,← BitVec.ofNat_add]
  exact eq ▸ sub

theorem slot_valid (bound : j < 256) : (l.slot j).Valid := (slot_inside v bound).1

theorem cursor_sessions : l.cursor.Disjoint l.sessionArea :=
  offsets_apart v.state.1 (by decide) (by change 200112+112*256 ≤ 245392; decide)
    (by decide) (by decide)

theorem seed_regions : Within l.seed l.stateArea ∧ l.seed.Disjoint l.cursor ∧
    l.seed.Disjoint l.sessionArea := by
  have full : l.stateArea.bytes = 245392 := rfl
  exact ⟨offset_within v.state.1 (by omega) (by decide),
    offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide),
    offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide)⟩

theorem slot_fields (bound : j < 256) :
    Within (l.stampField j) (l.slot j) ∧ Within (l.writeKey j) (l.slot j) ∧
    Within (l.sequenceField j) (l.slot j) ∧
    (l.stampField j).Disjoint (l.writeKey j) ∧ (l.writeKey j).Disjoint (l.sequenceField j) ∧
    (l.stampField j).Disjoint (l.sequenceField j) := by
  have room : (l.slot j).bytes = 112 := rfl
  have ok := slot_valid v bound
  rw [slot_key]
  exact ⟨offset_within ok (by omega) (by decide),offset_within ok (by omega) (by decide),
    offset_within ok (by omega) (by decide),
    offsets_apart ok (by decide) (by omega) (by decide) (by decide),
    offsets_apart ok (by decide) (by omega) (by decide) (by decide),
    offsets_apart ok (by decide) (by omega) (by decide) (by decide)⟩

theorem field_state (bound : j < 256) :
    Within (l.stampField j) l.stateArea ∧ Within (l.writeKey j) l.stateArea ∧
    Within (l.sequenceField j) l.stateArea := by
  have outer := (slot_inside v bound).trans (session_inside v)
  obtain ⟨a,b,c,_⟩ := slot_fields v bound
  exact ⟨a.trans outer,b.trans outer,c.trans outer⟩

end Discv5.SendMessage.Layout
