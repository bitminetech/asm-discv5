import Reference.Discv5ByteEqual

namespace Discv5.OwnedKey

def keyBytes (s : String) : List (BitVec 8) :=
  s.toUTF8.data.toList.map UInt8.toBitVec

/-- ENR key names assigned by the local core. -/
def ownedKeyNames : List String := ["id", "secp256k1", "ip", "udp", "ip6", "udp6"]

def ownedKeys : List (List (BitVec 8)) := ownedKeyNames.map keyBytes

def matchesKey (query : Nat → BitVec 8) (length : Nat) (key : List (BitVec 8)) : Bool :=
  key.length == length && (Discv5.Reference.byteEqual query (fun i => key[i]!) key.length == 1)

/-- The key is owned exactly when its full byte extent equals a configured name. -/
def reference (query : Nat → BitVec 8) (length : Nat) : BitVec 64 :=
  if ownedKeys.any (matchesKey query length) then 1 else 0

theorem reference_one_iff (query : Nat → BitVec 8) (length : Nat) :
    reference query length = 1 ↔
      ∃ key ∈ ownedKeys, key.length = length ∧ ∀ i < length, query i = key[i]! := by
  have values : (ownedKeys.any (matchesKey query length)) = true ↔
      ∃ key ∈ ownedKeys, key.length = length ∧ ∀ i < length, query i = key[i]! := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨key, mem, equal⟩
      have pieces := Bool.and_eq_true_iff.mp equal
      have len := beq_iff_eq.mp pieces.1
      have same := (Discv5.Reference.byteEqual_eq_one_iff query (fun i => key[i]!) key.length).mp (beq_iff_eq.mp pieces.2)
      exact ⟨key, mem, len, fun i hi => same i (len.symm ▸ hi)⟩
    · rintro ⟨key, mem, len, same⟩
      refine ⟨key, mem, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr len, ?_⟩⟩
      exact beq_iff_eq.mpr ((Discv5.Reference.byteEqual_eq_one_iff query (fun i => key[i]!) key.length).mpr (fun i hi => same i (len ▸ hi)))
  rw [← values]
  unfold reference
  cases ownedKeys.any (matchesKey query length) <;> decide

end Discv5.OwnedKey
