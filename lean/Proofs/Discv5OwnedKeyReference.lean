import Models.Discv5OwnedKeyImage
import Reference.Discv5OwnedKey

namespace Discv5.OwnedKey

abbrev Candidate := Fin 6

def start (i : Candidate) : Nat := Image.metadata[2 * i.val]!.toNat
def count (i : Candidate) : Nat := Image.metadata[2 * i.val + 1]!.toNat

def tableKey (i : Candidate) : List (BitVec 8) :=
  ((Image.names.drop (start i)).take (count i)).map UInt8.toBitVec

theorem keys_match_table : List.ofFn tableKey = ownedKeys := by decide +kernel

theorem table_key_length (i : Candidate) : (tableKey i).length = count i :=
  (by decide +kernel : ∀ j : Candidate, (tableKey j).length = count j) i

theorem table_bounds (i : Candidate) : start i + count i ≤ Image.names.length :=
  (by decide +kernel : ∀ j : Candidate, start j + count j ≤ Image.names.length) i

theorem table_lengths (i : Candidate) : count i ∈ [2, 3, 4, 9] :=
  (by decide +kernel : ∀ j : Candidate, count j ∈ [2, 3, 4, 9]) i

theorem table_byte (i : Candidate) (k : Nat) (inside : k < count i) :
    (tableKey i)[k]! = Image.names[start i + k]!.toBitVec := by
  have smaller : k < (tableKey i).length := by rw [table_key_length]; exact inside
  have sourceInside : start i + k < Image.names.length := by
    have bound := table_bounds i
    omega
  rw [getElem!_pos (tableKey i) k smaller, getElem!_pos Image.names (start i + k) sourceInside]
  simp only [tableKey, List.getElem_map, List.getElem_take, List.getElem_drop]

theorem matches_table (query : Nat → BitVec 8) (length : Nat) (i : Candidate) :
    matchesKey query length (tableKey i) =
      (count i == length && (Discv5.Reference.byteEqual query (fun k => (tableKey i)[k]!) (count i) == 1)) := by
  unfold matchesKey
  rw [table_key_length]

end Discv5.OwnedKey
