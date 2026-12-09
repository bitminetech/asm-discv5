import Models.Discv5CandidateInsertX86_64Boundary
import Reference.Discv5ByteEqual

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline

private theorem pack_octet (byte : Nat → BitVec 8) (start count index : Nat) (fits : index < count) :
    (Discv5.Reference.Closer.pack byte start count).extractLsb' (8 * (count - 1 - index)) 8 =
      byte (start + index) := by
  induction count generalizing start index with
  | zero => omega
  | succ count ih =>
    rw [Discv5.Reference.Closer.pack, BitVec.extractLsb'_cast]
    cases index with
    | zero =>
      change ((byte start) ++ Discv5.Reference.Closer.pack byte (start + 1) count).extractLsb'
        (8 * count) 8 = byte start
      rw [BitVec.extractLsb'_append_eq_of_le (Nat.le_refl (8 * count)), Nat.sub_self]
      exact BitVec.extractLsb'_eq_self
    | succ index =>
      rw [show 8 * (count + 1 - 1 - (index + 1)) = 8 * (count - 1 - index) by omega,
        BitVec.extractLsb'_append_eq_of_add_le (by omega)]
      rw [ih (start + 1) index (by omega)]
      congr 1
      omega

private theorem pack_congr (a b : Nat → BitVec 8) (start count : Nat)
    (same : ∀ i, start ≤ i → i < start + count → a i = b i) :
    Discv5.Reference.Closer.pack a start count = Discv5.Reference.Closer.pack b start count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    rw [Discv5.Reference.Closer.pack, Discv5.Reference.Closer.pack,
      same start (by omega) (by omega), ih (start + 1) (fun i lo hi => same i (by omega) (by omega))]

theorem identifier_bytes {a b : Mem} {left right : Address} :
    identifier a left = identifier b right ↔
      ∀ j < 32, a.read (left + BitVec.ofNat 64 j) = b.read (right + BitVec.ofNat 64 j) := by
  constructor
  · intro same j fits
    have octet := congrArg (fun value : BitVec 256 => value.extractLsb' (8 * (32 - 1 - j)) 8) same
    change ((Discv5.Reference.Closer.pack _ 0 32).extractLsb' _ 8) =
      ((Discv5.Reference.Closer.pack _ 0 32).extractLsb' _ 8) at octet
    rw [pack_octet _ 0 32 j fits, pack_octet _ 0 32 j fits, Nat.zero_add] at octet
    exact octet
  · intro same
    exact pack_congr _ _ 0 32 (fun i _ fit => same i fit)

theorem compare_id {a b : Mem} {left right : Address} :
    Discv5.Reference.byteEqual (fun j => a.read (left + BitVec.ofNat 64 j))
      (fun j => b.read (right + BitVec.ofNat 64 j)) 32 =
      if identifier a left = identifier b right then 1 else 0 := by
  have equivalent :
      Discv5.Reference.byteEqual (fun j => a.read (left + BitVec.ofNat 64 j))
        (fun j => b.read (right + BitVec.ofNat 64 j)) 32 = 1 ↔
        identifier a left = identifier b right :=
    (Discv5.Reference.byteEqual_eq_one_iff _ _ _).trans identifier_bytes.symm
  unfold Discv5.Reference.byteEqual at equivalent ⊢
  split <;> simp_all

end Discv5.CandidateInsert.X86_64
