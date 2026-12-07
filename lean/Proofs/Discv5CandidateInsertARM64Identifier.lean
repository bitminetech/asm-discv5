import Models.Discv5CandidateInsertARM64

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline

theorem identifier_byte (m : Memory) (base : Address) (i : Fin 32) :
    (identifier m base).extractLsb' (8 * (31 - i.val)) 8 =
      m.read8 (base + BitVec.ofNat 64 i.val) := by
  have index : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨
      i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨
      i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨
      i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 ∨
      i.val = 30 ∨ i.val = 31 := by omega
  rcases index with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rw [h]
    simp only [identifier, Reference.Closer.pack, Discv5.Model.Closer.ARM64.word,
      Discv5.Model.Closer.ARM64.offset, rev64, Memory.read64]
    repeat first
    | rw [BitVec.extractLsb'_cast]
    | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    | rw [BitVec.extractLsb'_eq_self]
    simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_zero]

theorem byte_equal_of_identifiers {m n : Memory} {a b : Address}
    (same : identifier m a = identifier n b) (i : Nat) (hi : i < 32) :
    m.read8 (a + BitVec.ofNat 64 i) = n.read8 (b + BitVec.ofNat 64 i) := by
  rw [← identifier_byte m a ⟨i, hi⟩, ← identifier_byte n b ⟨i, hi⟩, same]

theorem identifier_eq_of_bytes {m n : Memory} {a b : Address}
    (equalBytes : ∀ j < 32, m.read8 (a + BitVec.ofNat 64 j) = n.read8 (b + BitVec.ofNat 64 j)) :
    identifier m a = identifier n b := by
  have wordEq (i : Nat) (hi : i < 4) : Discv5.Model.Closer.ARM64.word m a i =
      Discv5.Model.Closer.ARM64.word n b i := by
    unfold Discv5.Model.Closer.ARM64.word Discv5.Model.Closer.ARM64.offset
    apply congrArg rev64
    have atByte (j : Nat) (hj : j < 8) :
        m.read8 (a + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) =
          n.read8 (b + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact equalBytes (8*i+j) (by omega)
    unfold Memory.read64
    rw [atByte 0 (by decide), atByte 1 (by decide), atByte 2 (by decide), atByte 3 (by decide),
      atByte 4 (by decide), atByte 5 (by decide), atByte 6 (by decide), atByte 7 (by decide)]
  unfold identifier
  simp only [Reference.Closer.pack]
  rw [wordEq 0 (by decide), wordEq 1 (by decide), wordEq 2 (by decide), wordEq 3 (by decide)]

theorem equal_reference {memory : Memory} {left right : Address} :
    Discv5.Reference.byteEqual (fun i => memory.read8 (left + BitVec.ofNat 64 i))
      (fun i => memory.read8 (right + BitVec.ofNat 64 i)) 32 =
      (if identifier memory left = identifier memory right then 1 else 0) := by
  unfold Discv5.Reference.byteEqual
  have matchBytes : ((List.range 32).all fun i =>
      memory.read8 (left + BitVec.ofNat 64 i) == memory.read8 (right + BitVec.ofNat 64 i)) = true ↔
      identifier memory left = identifier memory right := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    exact ⟨identifier_eq_of_bytes, byte_equal_of_identifiers⟩
  by_cases same : identifier memory left = identifier memory right
  · simp only [if_pos same, if_pos (matchBytes.mpr same)]
  · simp only [if_neg same, if_neg (fun h => same (matchBytes.mp h))]

end Discv5.CandidateInsert.ARM64
