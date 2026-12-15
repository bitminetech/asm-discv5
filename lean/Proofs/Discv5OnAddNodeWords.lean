import Proofs.Discv5OnAddNodePublication

namespace Discv5.OnAddNode

open Discv5.ENRDecode
open Discv5.ENREndpoint (addressWord nativeIPv4 nativePort RecordFields)

def word32 (m : Octets) (base : Nat) : BitVec 32 :=
  m (base+3) ++ m (base+2) ++ m (base+1) ++ m (base+0)

def word64 (m : Octets) (base : Nat) : BitVec 64 :=
  m (base+7) ++ m (base+6) ++ m (base+5) ++ m (base+4) ++
    m (base+3) ++ m (base+2) ++ m (base+1) ++ m (base+0)

private theorem le_lane {m : Octets} {start n : Nat}
    (h : Slice m start (littleEndian 8 n)) (bound : n < 2^64) (i : Nat) (fit : i < 8) :
    m (start+i) = (BitVec.ofNat 64 n).extractLsb' (8*i) 8 := by
  rw [h i (by simpa [littleEndian] using fit)]
  apply BitVec.eq_of_toNat_eq
  simp only [littleEndian, List.getElem_map, List.getElem_range, UInt8.toBitVec_ofNat',
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.shiftRight_eq_div_pow,
    Nat.pow_mul]

theorem le_word {m : Octets} {start n : Nat}
    (h : Slice m start (littleEndian 8 n)) (bound : n < 2^64) :
    word64 m start = BitVec.ofNat 64 n := by
  have lane := le_lane h bound
  unfold word64
  rw [lane 7 (by decide), lane 6 (by decide), lane 5 (by decide), lane 4 (by decide),
    lane 3 (by decide), lane 2 (by decide), lane 1 (by decide), lane 0 (by decide)]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8),
    BitVec.extractLsb'_eq_self]

theorem pack_low {n k : Nat} (x : BitVec n) (b : BitVec k) :
    (x.setWidth 64 <<< k) ||| b.setWidth 64 = (x ++ b).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append]
  by_cases h : i < k
  · simp [hi,h]
  · have outside : b.getLsbD i = false := Bool.eq_false_iff.mpr (fun e => h (BitVec.lt_of_getLsbD e))
    simp [hi, h, outside, show i-k < 64 by omega]

theorem pack_high {n k : Nat} (x : BitVec n) (b : BitVec k) :
    b.setWidth 64 ||| (x.setWidth 64 <<< k) = (x ++ b).setWidth 64 := by
  rw [BitVec.or_comm, pack_low]

private theorem widen (b : BitVec 8) : BitVec.ofNat 64 b.toNat = b.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

private theorem pack8 (a : Array UInt8) (start : Nat) :
    addressWord a start 8 =
      (a[start+7]!.toBitVec ++ a[start+6]!.toBitVec ++ a[start+5]!.toBitVec ++ a[start+4]!.toBitVec ++
       a[start+3]!.toBitVec ++ a[start+2]!.toBitVec ++ a[start+1]!.toBitVec ++ a[start]!.toBitVec) := by
  let b (i : Nat) := a[start+i]!.toBitVec
  let z (i : Nat) := BitVec.ofNat 64 (b i).toNat
  change (((((((0#64 ||| (z 0 <<< 0)) ||| (z 1 <<< 8)) ||| (z 2 <<< 16)) ||| (z 3 <<< 24)) |||
    (z 4 <<< 32)) ||| (z 5 <<< 40)) ||| (z 6 <<< 48)) ||| (z 7 <<< 56) =
    b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0
  simp only [z, widen]
  rw [BitVec.shiftLeft_zero, BitVec.zero_or, pack_high, pack_high, pack_high, pack_high,
    pack_high, pack_high, pack_high, BitVec.setWidth_eq]
  simp only [BitVec.append_assoc, BitVec.cast_eq]

private theorem pack4 (a : Vector UInt8 4) :
    nativeIPv4 a = (a.toArray[3]!.toBitVec ++ a.toArray[2]!.toBitVec ++ a.toArray[1]!.toBitVec ++
      a.toArray[0]!.toBitVec) := by
  let b (i : Nat) := a.toArray[i]!.toBitVec
  let z (i : Nat) := BitVec.ofNat 64 (b i).toNat
  change ((((0#64 ||| (z 0 <<< 0)) ||| (z 1 <<< 8)) ||| (z 2 <<< 16)) |||
    (z 3 <<< 24)).truncate 32 = b 3 ++ b 2 ++ b 1 ++ b 0
  simp only [z, widen]
  rw [BitVec.shiftLeft_zero, BitVec.zero_or, pack_high, pack_high, pack_high]
  change BitVec.setWidth 32 _ = _
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  simp only [BitVec.append_assoc, BitVec.cast_eq]

theorem address4 {m : Octets} {start : Nat} {a : Option (Vector UInt8 4)}
    (s : Slice m start (addressField 8 a)) :
    word32 m start = (a.map nativeIPv4).getD 0 := by
  cases a with
  | none =>
    have h (i : Nat) (fit : i < 4) : m (start+i) = 0 := by
      rw [s _ (by simp [addressField]; omega)]
      simp only [addressField, Option.map_none, Option.getD_none, List.length_nil, Nat.sub_zero, List.nil_append, List.getElem_replicate] <;> rfl
    unfold word32
    rw [h 3 (by decide), h 2 (by decide), h 1 (by decide), h 0 (by decide)]
    rfl
  | some ip =>
    have h : Slice m start ip.toArray.toList := s.left
    have get (i : Nat) (fit : i < 4) := h.atArray (i := i) (by simpa using fit)
    change word32 m start = nativeIPv4 ip
    rw [word32, pack4, get 3 (by decide), get 2 (by decide), get 1 (by decide), get 0 (by decide)]

theorem address6 {m : Octets} {start : Nat} {a : Option (Vector UInt8 16)}
    (s : Slice m start (addressField 16 a)) (off : Nat) (bound : off ≤ 8) :
    word64 m (start+off) = (a.map fun ip => addressWord ip.toArray off 8).getD 0 := by
  cases a with
  | none =>
    have h (i : Nat) (fit : i < 8) : m (start+off+i) = 0 := by
      rw [Nat.add_assoc, s _ (by simp [addressField]; omega)]
      simp only [addressField, Option.map_none, Option.getD_none, List.length_nil, Nat.sub_zero, List.nil_append, List.getElem_replicate] <;> rfl
    unfold word64
    rw [h 7 (by decide), h 6 (by decide), h 5 (by decide), h 4 (by decide),
      h 3 (by decide), h 2 (by decide), h 1 (by decide), h 0 (by decide)]
    rfl
  | some ip =>
    have h : Slice m start ip.toArray.toList := s.left
    have get (i : Nat) (fit : i < 8) : m (start+off+i) = ip.toArray[off+i]!.toBitVec := by
      rw [Nat.add_assoc]
      exact h.atArray (by simp; omega)
    change word64 m (start+off) = addressWord ip.toArray off 8
    rw [word64, pack8, get 7 (by decide), get 6 (by decide), get 5 (by decide), get 4 (by decide),
      get 3 (by decide), get 2 (by decide), get 1 (by decide), get 0 (by decide)]
    rfl

end Discv5.OnAddNode
