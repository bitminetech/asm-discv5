import Reference.Discv5MsgField

namespace Discv5.Reference.MsgField

def select (start : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | _ :: _, 0 => some start
  | width :: rest, index + 1 => select (start + width) rest index

theorem select_eq (spans : List Nat) (start index : Nat) :
    select start spans index =
      if index < spans.length then some (start + (spans.take index).sum) else none := by
  induction spans generalizing start index with
  | nil => simp [select]
  | cons width rest ih =>
    cases index with
    | zero => simp [select]
    | succ k => simp [select, ih, Nat.add_assoc]

theorem field_eq (layout : Layout) (index : Nat) :
    select 1 layout.childSpans index = layout.field index := by
  simp [select_eq, Layout.field, subtreeStart]

theorem sum_positive {widths : List Nat}
    (positive : ∀ n ∈ widths, 0 < n) : widths.length ≤ widths.sum := by
  induction widths with
  | nil => exact Nat.le_refl 0
  | cons width rest ih =>
    simp only [List.length_cons, List.sum_cons]
    have current := positive width (List.mem_cons_self)
    have remaining := ih (fun n found => positive n (List.mem_cons_of_mem _ found))
    omega

theorem addr_exact (base : BitVec 64) (index : Nat) :
    base + (BitVec.ofNat 64 index <<< 5) = recordAddress base index := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [recordSize, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.mod_mul_mod]
  omega

theorem advance_exact (index width : Nat) :
    BitVec.ofNat 64 index + BitVec.ofNat 64 width = BitVec.ofNat 64 (index + width) :=
  (BitVec.ofNat_add index width).symm

theorem dec_exact (index : Nat) (positive : 0 < index) :
    BitVec.ofNat 64 index - 1#64 = BitVec.ofNat 64 (index - 1) := by
  have same : index - 1 + 1 = index := by omega
  rw [← same, BitVec.ofNat_add, BitVec.add_sub_cancel, Nat.add_sub_cancel]

end Discv5.Reference.MsgField
