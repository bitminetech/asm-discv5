import Models.Discv5NodeAddX86_64Boundary

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd (idBytes)
open Discv5.LogDistance.X86_64 (idWord readNodeId)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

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

private theorem swapped_byte (m : Mem) (base : Val) (lane : Nat) (fit : lane < 8) :
    (Value.bswap .q (m.readSize .q base)).extractLsb' (8 * (7-lane)) 8 =
      m.read (base + BitVec.ofNat 64 lane) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb']
  have bound : 8 * (7-lane) + i < 64 := by omega
  rw [swap_bit _ _ bound]
  have idx : 8 * (7 - (8 * (7-lane) + i) / 8) + (8 * (7-lane) + i) % 8 = 8*lane+i := by omega
  rw [idx, show m.readSize .q base = m.readN base 8 from rfl, readN_bit m base 8 lane i fit hi (by omega)]
  simp [hi]

theorem node_id_at (m : Mem) (base : Val) {i : Nat} (fit : i < 32) :
    idBytes (readNodeId m base) i = m.read (base + BitVec.ofNat 64 i) := by
  let group := i/8
  let lane := i%8
  have laneFit : lane<8 := Nat.mod_lt _ (by decide)
  have idx : i=8*group+lane := (Nat.mod_add_div i 8).symm.trans (Nat.add_comm _ _)
  have choices : group=0 ∨ group=1 ∨ group=2 ∨ group=3 := by omega
  have extracts : (readNodeId m base).extractLsb' (8*(31-i)) 8 =
      (idWord m base group).extractLsb' (8*(7-lane)) 8 := by
    unfold readNodeId
    rcases choices with h | h | h | h
    · rw [h, BitVec.extractLsb'_append_eq_of_le (by omega : 192≤8*(31-i))]
      rw [show 8*(31-i)-192=8*(7-lane) by omega]
    · rw [h, BitVec.extractLsb'_append_eq_of_add_le (by omega : 8*(31-i)+8≤192),
        BitVec.extractLsb'_append_eq_of_le (by omega : 128≤8*(31-i))]
      rw [show 8*(31-i)-128=8*(7-lane) by omega]
    · rw [h, BitVec.extractLsb'_append_eq_of_add_le (by omega : 8*(31-i)+8≤192),
        BitVec.extractLsb'_append_eq_of_add_le (by omega : 8*(31-i)+8≤128),
        BitVec.extractLsb'_append_eq_of_le (by omega : 64≤8*(31-i))]
      rw [show 8*(31-i)-64=8*(7-lane) by omega]
    · rw [h, BitVec.extractLsb'_append_eq_of_add_le (by omega : 8*(31-i)+8≤192),
        BitVec.extractLsb'_append_eq_of_add_le (by omega : 8*(31-i)+8≤128),
        BitVec.extractLsb'_append_eq_of_add_le (by omega : 8*(31-i)+8≤64)]
      rw [show 8*(31-i)=8*(7-lane) by omega]
  unfold idBytes
  rw [extracts, idWord, swapped_byte _ _ lane laneFit, BitVec.add_assoc, ← BitVec.ofNat_add, ← idx]

end Discv5.NodeAdd.X86_64
