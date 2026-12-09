import Proofs.Discv5CandidateInsertX86_64CloserChecked
import Proofs.Discv5CandidateInsertX86_64Reference

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem byte_piece (v : Val) (i k : Nat) (inWord : i < 64) (piece : k < 8) :
    ((((v >>> (8 * k)) &&& (255 : Val)) <<< (8 * (7 - k)))).getLsbD i =
      if i / 8 = 7 - k then v.getLsbD (8 * k + i % 8) else false := by
  have mask (j : Nat) : (255 : Val).getLsbD j = decide (j < 8) := by
    change (2^8 - 1 : Nat).testBit j = _
    exact Nat.testBit_two_pow_sub_one 8 j
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask]
  by_cases selected : i / 8 = 7 - k
  · have after : ¬ i < 8 * (7 - k) := by omega
    have lane : i - 8 * (7 - k) = i % 8 := by omega
    simp [selected, after, inWord, lane, Nat.mod_lt _ (by decide : 0 < 8)]
  · by_cases before : i < 8 * (7 - k)
    · simp [before, selected]
    · have after : ¬ i - 8 * (7 - k) < 8 := by omega
      simp [before, selected, after]

private theorem swap_bit (v : Val) (i : Nat) (hi : i < 64) :
    (Value.bswap .q v).getLsbD i = v.getLsbD (8 * (7 - i / 8) + i % 8) := by
  change (Value.byteRev 8 (v &&& BitVec.allOnes 64)).getLsbD i = _
  rw [BitVec.and_allOnes]
  have zero : (0 : Val).getLsbD i = false := by simp [BitVec.getLsbD]
  simp only [Value.byteRev, show List.range 8 = [0,1,2,3,4,5,6,7] by decide +kernel,
    List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or, zero]
  have term (k : Nat) (hk : k < 8) :
      (((v >>> (8 * k)) &&& (255 : Val)) <<< (8 * (8 - 1 - k))).getLsbD i =
        if i / 8 = 7 - k then v.getLsbD (8 * k + i % 8) else false := byte_piece v i k hi hk
  simp only [term 0 (by decide), term 1 (by decide), term 2 (by decide), term 3 (by decide),
    term 4 (by decide), term 5 (by decide), term 6 (by decide), term 7 (by decide)]
  have window : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨
      i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases window with h | h | h | h | h | h | h | h <;> simp [h]

theorem swap_octets (v : Val) : Value.bswap .q v =
    (v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++
     v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [swap_bit _ _ hi]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;> simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, ↓reduceIte, decide_true, Bool.true_and]
private theorem readN_bit (m : Mem) (a : Val) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) (word : 8 * byte + i < 64) :
    (m.readN a n).getLsbD (8 * byte + i) = (m.read (a + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing a byte with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases byte with
    | zero => simp [bit, show i < 64 by omega]
    | succ byte =>
      have ge : ¬8 * (byte + 1) + i < 8 := by omega
      have sub : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
      simp only [word, decide_true, ge, decide_false, Bool.not_false, Bool.true_and, sub,
        BitVec.getLsbD_of_ge (m.read a) _ (by omega : 8 ≤ 8 * (byte + 1) + i), Bool.or_false]
      rw [ih _ _ (by omega) (by omega), BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 byte]

private theorem read_byte (m : Mem) (a : Val) (byte : Nat) (within : byte < 8) :
    (m.readSize .q a).extractLsb' (8 * byte) 8 = m.read (a + BitVec.ofNat 64 byte) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', show m.readSize .q a = m.readN a 8 from rfl, readN_bit m a 8 byte i within hi (by omega)]
  simp [hi]

theorem closer_word_bytes (m : Mem) (a : Val) :
    Value.bswap .q (m.readSize .q a) =
      Reference.Closer.pack (fun i => m.read (a + BitVec.ofNat 64 i)) 0 8 := by
  rw [swap_octets]
  have b0 := read_byte m a 0 (by decide)
  have b1 := read_byte m a 1 (by decide)
  have b2 := read_byte m a 2 (by decide)
  have b3 := read_byte m a 3 (by decide)
  have b4 := read_byte m a 4 (by decide)
  have b5 := read_byte m a 5 (by decide)
  have b6 := read_byte m a 6 (by decide)
  have b7 := read_byte m a 7 (by decide)
  simp only [Nat.reduceMul] at b0 b1 b2 b3 b4 b5 b6 b7
  rw [b0, b1, b2, b3, b4, b5, b6, b7]
  simp [Reference.Closer.pack]
  repeat rw [BitVec.append_assoc]
  rfl

theorem closer_words_identifier (m : Mem) (a : Val) :
    Reference.Closer.pack (Discv5.Model.Closer.X86_64.word m a) 0 4 = identifier m a := by
  simp [Reference.Closer.pack, Discv5.Model.Closer.X86_64.word,
    Discv5.Model.Closer.X86_64.offset, closer_word_bytes, identifier, BitVec.add_comm, BitVec.add_assoc]
  have address (j k : Val) : j + (a + k) = a + (j + k) := by rw [bv_add_left_comm]
  simp only [address, BitVec.reduceAdd]
  generalize h0 : m.read a = b0
  generalize h1 : m.read (a + 1#64) = b1
  generalize h2 : m.read (a + 2#64) = b2
  generalize h3 : m.read (a + 3#64) = b3
  generalize h4 : m.read (a + 4#64) = b4
  generalize h5 : m.read (a + 5#64) = b5
  generalize h6 : m.read (a + 6#64) = b6
  generalize h7 : m.read (a + 7#64) = b7
  generalize h8 : m.read (a + 8#64) = b8
  generalize h9 : m.read (a + 9#64) = b9
  generalize h10 : m.read (a + 10#64) = b10
  generalize h11 : m.read (a + 11#64) = b11
  generalize h12 : m.read (a + 12#64) = b12
  generalize h13 : m.read (a + 13#64) = b13
  generalize h14 : m.read (a + 14#64) = b14
  generalize h15 : m.read (a + 15#64) = b15
  generalize h16 : m.read (a + 16#64) = b16
  generalize h17 : m.read (a + 17#64) = b17
  generalize h18 : m.read (a + 18#64) = b18
  generalize h19 : m.read (a + 19#64) = b19
  generalize h20 : m.read (a + 20#64) = b20
  generalize h21 : m.read (a + 21#64) = b21
  generalize h22 : m.read (a + 22#64) = b22
  generalize h23 : m.read (a + 23#64) = b23
  generalize h24 : m.read (a + 24#64) = b24
  generalize h25 : m.read (a + 25#64) = b25
  generalize h26 : m.read (a + 26#64) = b26
  generalize h27 : m.read (a + 27#64) = b27
  generalize h28 : m.read (a + 28#64) = b28
  generalize h29 : m.read (a + 29#64) = b29
  generalize h30 : m.read (a + 30#64) = b30
  generalize h31 : m.read (a + 31#64) = b31
  repeat rw [BitVec.append_assoc]
  rfl

theorem closerReference {a : Authority} {initial s : Cpu} {index : Nat}
    (entry : Entry a initial) (inside : index < count initial) (ready : CloserCall initial s index) :
    Discv5.Requirements.Closer.X86_64.referenceResult (enteredCloser initial s) =
      Reference.Closer.compare (identifier initial.mem (node initial))
        (identifier initial.mem (slot initial index)) (identifier initial.mem (lookup initial)) := by
  let entered := enteredCloser initial s
  have frame := (enter_closer entry ready).2.1.outside
  have left : Discv5.Requirements.Closer.X86_64.left entered = node initial := ready.left
  have right : Discv5.Requirements.Closer.X86_64.right entered = slot initial index := ready.right
  have target : Discv5.Requirements.Closer.X86_64.target entered = lookup initial := ready.target
  have leftStable : identifier entered.mem (node initial) = identifier initial.mem (node initial) :=
    identifier_bytes.mpr (fun k hk => frame.nodeByte entry k hk)
  have rightStable : identifier entered.mem (slot initial index) = identifier initial.mem (slot initial index) :=
    identifier_bytes.mpr (fun k hk => frame.slotByte entry inside hk)
  have targetStable : identifier entered.mem (lookup initial) = identifier initial.mem (lookup initial) := by
    apply identifier_bytes.mpr
    intro k hk
    apply frame.lookupByte entry
    exact Discv5.Bucket.X86_64.offset_in entry.lookupValid (by change k < Discv5.Reference.CandidateFind.lookupSize; unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize; omega)
  unfold Discv5.Requirements.Closer.X86_64.referenceResult
  rw [closer_words_identifier, closer_words_identifier, closer_words_identifier, left, right, target,
    leftStable, rightStable, targetStable]

end Discv5.CandidateInsert.X86_64
