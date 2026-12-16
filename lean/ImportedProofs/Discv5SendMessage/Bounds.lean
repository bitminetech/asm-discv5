import ImportedProofs.Discv5SendMessage.Layout

namespace Discv5.SendMessage

open Crypto.Baseline (Address Region)
open PacketEncode.Layout (WellLocated)
open Layout (atOffset)

def Within (a b : Region) : Prop :=
  a.Valid ∧ ∀ x, a.Contains x → b.Contains x

theorem Within.left {a b c : Region} (one : Within a b) (apart : b.Disjoint c) :
    a.Disjoint c :=
  fun x h => apart x ⟨one.2 x h.1,h.2⟩

theorem Within.right {a b c : Region} (one : Within a b) (apart : c.Disjoint b) :
    c.Disjoint a :=
  fun x h => apart x ⟨h.1,one.2 x h.2⟩

theorem disjoint_flip {a b : Region} (apart : a.Disjoint b) : b.Disjoint a :=
  fun x h => apart x ⟨h.2,h.1⟩

theorem Within.trans {a b c : Region} (one : Within a b) (two : Within b c) :
    Within a c := ⟨one.1,fun x h => two.2 x (one.2 x h)⟩

variable {r : Region} {off n : Nat}

theorem offset_nat (ok : r.Valid) (room : off + n ≤ r.bytes) (pos : 0 < n) :
    (atOffset r off n).base.toNat = r.base.toNat + off := by
  unfold Region.Valid at ok
  simp only [atOffset,BitVec.toNat_add,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : off < 2^64),Nat.mod_eq_of_lt (by omega)]

theorem offset_within (ok : r.Valid) (room : off + n ≤ r.bytes) (pos : 0 < n) :
    Within (atOffset r off n) r := by
  have base := offset_nat ok room pos
  have size : (atOffset r off n).bytes = n := rfl
  unfold Region.Valid at ok
  constructor
  · unfold Region.Valid
    omega
  · intro x member
    unfold Region.Contains at *
    omega

theorem offset_aligned (ok : WellLocated r) (room : off + n ≤ r.bytes) (pos : 0 < n)
    (align : off % 8 = 0) : WellLocated (atOffset r off n) := by
  refine ⟨(offset_within ok.1 room pos).1,?_⟩
  rw [offset_nat ok.1 room pos,Nat.add_mod,ok.2,align]

theorem offsets_apart {other size : Nat} (ok : r.Valid)
    (before : off + n ≤ other) (room : other + size ≤ r.bytes)
    (one : 0 < n) (two : 0 < size) :
    (atOffset r off n).Disjoint (atOffset r other size) := by
  have left := offset_nat ok (off := off) (by omega : off + n ≤ r.bytes) one
  have right := offset_nat ok room two
  have len : (atOffset r off n).bytes = n := rfl
  intro x h
  unfold Region.Contains at h
  omega

private theorem search_bound (slots : Nat → SessionFind.Slot) (id ep : Nat → BitVec 8)
    (start count j : Nat) (found : SessionFind.search slots id ep start count = some j) :
    start ≤ j ∧ j < start + count := by
  induction count generalizing start with
  | zero => simp [SessionFind.search] at found
  | succ n ih =>
    rw [SessionFind.search] at found
    split at found
    · cases found
      omega
    · have := ih (start+1) found
      omega

theorem selected_bound {i : Input} {j : Nat} (found : selected i = some j) :
    j < 256 := (search_bound (fun k => (i.sessions k).slot) i.idByte i.endpointByte
      0 SessionFind.slotCount j found).2

end Discv5.SendMessage
