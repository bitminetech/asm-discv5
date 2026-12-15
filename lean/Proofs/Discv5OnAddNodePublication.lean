import Proofs.Discv5OnAddNodeRouting

namespace Discv5.OnAddNode

open Discv5.ENRDecode

abbrev Octets := Nat → BitVec 8

/-- A byte-level view shared by the native output adapters. -/
def Slice (m : Octets) (start : Nat) (xs : List UInt8) : Prop :=
  ∀ i, (hi : i < xs.length) → m (start+i) = xs[i].toBitVec

namespace Slice

variable {m : Octets} {start : Nat} {xs ys : List UInt8}

theorem left (s : Slice m start (xs ++ ys)) : Slice m start xs := by
  intro i hi
  rw [s i (by simp; omega), List.getElem_append_left hi]

theorem right (s : Slice m start (xs ++ ys)) : Slice m (start+xs.length) ys := by
  intro i hi
  rw [Nat.add_assoc, s _ (by simp; omega), List.getElem_append_right (by omega)]
  simp

theorem fromList {n : Nat} (same : (List.range n).map m = xs.map UInt8.toBitVec) :
    Slice m 0 xs := by
  have len := congrArg List.length same
  simp only [List.length_map, List.length_range] at len
  intro i hi
  have val := congrArg (fun l : List (BitVec 8) => l[i]!) same
  dsimp only at val
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)] at val
  simpa only [List.getElem_map, List.getElem_range, Nat.zero_add] using val

theorem tail (s : Slice m start xs) (cut : Nat) : Slice m (start+cut) (xs.drop cut) := by
  intro i hi
  rw [Nat.add_assoc, s _ (by simp at hi; omega), List.getElem_drop]

theorem atArray {a : Array UInt8} (s : Slice m start a.toList) {i : Nat} (hi : i < a.size) :
    m (start+i) = a[i]!.toBitVec := by
  rw [s i (by simpa using hi), getElem!_pos a i hi]
  simp

end Slice

structure Published (m : Octets) (r : CheckedRecord) : Prop where
  id : Slice m 0 r.nodeId.toArray.toList
  key : Slice m 32 r.publicKey.data.toList
  reserved : Slice m 65 (List.replicate 7 0)
  sequence : Slice m 72 (littleEndian 8 r.record.seq.toNat)
  ip4 : Slice m 80 (addressField 8 r.ipv4)
  udp4 : Slice m 88 (littleEndian 8 ((r.udp4.map UInt16.toNat).getD 0))
  ip6 : Slice m 96 (addressField 16 r.ipv6)
  udp6 : Slice m 112 (littleEndian 8 ((r.udp6.map UInt16.toNat).getD 0))
  flags : Slice m 120 (littleEndian 8 r.presence)

private theorem address_length {n room : Nat} (ip : Option (Vector UInt8 n)) (fit : n ≤ room) :
    (addressField room ip).length = room := by
  cases ip <;> simp [addressField] <;> omega

theorem published {m : Octets} {r : CheckedRecord} {bytes : List UInt8}
    (size : r.publicKey.size = 33) (ok : r.publish = .ok bytes) (raw : Slice m 0 bytes) :
    Published m r := by
  cases spans : recordSpans r.record with
  | error e => simp [CheckedRecord.publish, spans, bind, Except.bind] at ok
  | ok rows =>
    simp only [CheckedRecord.publish, spans, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
    subst bytes
    simp only [List.append_assoc] at raw
    have len : r.publicKey.data.toList.length = 33 := size
    have id := raw.left
    have stage1 := raw.right
    simp only [Array.length_toList, Vector.size_toArray, Nat.zero_add] at stage1
    have key := stage1.left
    have stage2 := stage1.right
    rw [len] at stage2
    have stage3 := stage2.right
    rw [List.length_replicate] at stage3
    have le (x : Nat) : (littleEndian 8 x).length = 8 := by simp [littleEndian]
    have stage4 := stage3.right
    rw [le] at stage4
    have stage5 := stage4.right
    rw [address_length _ (by decide)] at stage5
    have stage6 := stage5.right
    rw [le] at stage6
    have stage7 := stage6.right
    rw [address_length _ (by decide)] at stage7
    have stage8 := stage7.right
    rw [le] at stage8
    exact ⟨id, key, stage2.left, stage3.left, stage4.left, stage5.left, stage6.left,
      stage7.left, stage8.left⟩

end Discv5.OnAddNode
