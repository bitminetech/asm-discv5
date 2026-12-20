import ImportedProofs.Secp256k1Sign.RecordChangeJournal

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)

abbrev ReadByte := Address → BitVec 8

def window (read : ReadByte) (base : Address) : StateBytes :=
  fun i => read (base + BitVec.ofNat 64 i)

/-- Include backing addresses in the frame so the same proof covers mapped RAM. -/
structure Transfer (physical : Address → Address) (before after : ReadByte)
    (dst src : Address) : Prop where
  bytes : ∀ i < 1544, window after dst i = window before src i
  frame : ∀ a, (∀ j < 1544, physical a ≠ physical (dst + BitVec.ofNat 64 j)) →
    after a = before a

variable {physical : Address → Address} {before after : ReadByte} {stateBase tmp : Address}

theorem Transfer.snapshot (copy : Transfer physical before after tmp (stateBase + 496))
    (apart : ∀ i < 2096, ∀ j < 1544,
      physical (stateBase + BitVec.ofNat 64 i) ≠ physical (tmp + BitVec.ofNat 64 j)) :
    Snapshot (window before stateBase) (window after tmp) ∧
    Same (window after stateBase) (window before stateBase) := by
  refine ⟨fun i hi => ?_,fun i hi => copy.frame _ (apart i hi)⟩
  simpa only [window,BitVec.ofNat_add,← BitVec.add_assoc] using copy.bytes i hi

theorem Transfer.restore (copy : Transfer physical before after (stateBase + 496) tmp)
    (unique : ∀ i < 2096, ∀ j < 2096,
      physical (stateBase + BitVec.ofNat 64 i) = physical (stateBase + BitVec.ofNat 64 j) → i = j) :
    Restore (window before stateBase) (window before tmp) (window after stateBase) := by
  intro i hi
  split
  · have eq := copy.bytes (i-496) (by omega)
    rw [window,show stateBase + 496 + BitVec.ofNat 64 (i-496) = stateBase + BitVec.ofNat 64 i by
      rw [show (496 : Address) = BitVec.ofNat 64 496 from rfl,BitVec.add_assoc,← BitVec.ofNat_add,
        show 496+(i-496) = i by omega]] at eq
    exact eq
  · apply copy.frame
    intro j hj aliased
    have := unique i hi (496+j) (by omega) (by
      simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using aliased)
    omega

theorem direct_unique (a : Address) (i : Nat) (hi : i < 2096) (j : Nat) (hj : j < 2096)
    (eq : id (a + BitVec.ofNat 64 i) = id (a + BitVec.ofNat 64 j)) : i = j := by
  have same := congrArg (fun w : Address => (w - a).toNat) eq
  simp only [id,BitVec.add_comm a,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at same
  exact same

end Discv5.RecordBuild.Change
