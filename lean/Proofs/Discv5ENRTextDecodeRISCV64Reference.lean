import Proofs.Discv5ENRTextDecodeRISCV64Front

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

structure TextSnapshot (p : Placement) (s : Machine) (base input output : Address)
    (bytes : List (BitVec 8)) : Prop where
  count : bytes.length = (countWord p s input).toNat
  prefixOctets : 4 ≤ bytes.length → ∀ i < 4,
    bytes[i]? = some (octet p (prefixStart p s base input output) (inputAddress p s base input output) i)

private theorem prefix_concrete {p : Placement} {s : Machine} {base input output : Address}
    {b0 b1 b2 b3 : BitVec 8} {tail : List (BitVec 8)}
    (h : TextSnapshot p s base input output (b0 :: b1 :: b2 :: b3 :: tail)) :
    prefixValid p s base input output ↔ b0 = 101#8 ∧ b1 = 110#8 ∧ b2 = 114#8 ∧ b3 = 58#8 := by
  have fit : 4 ≤ (b0 :: b1 :: b2 :: b3 :: tail).length := by simp
  have o0 := Option.some.inj (h.prefixOctets fit 0 (by decide))
  have o1 := Option.some.inj (h.prefixOctets fit 1 (by decide))
  have o2 := Option.some.inj (h.prefixOctets fit 2 (by decide))
  have o3 := Option.some.inj (h.prefixOctets fit 3 (by decide))
  constructor
  · intro h
    exact ⟨o0.trans (h 0 (by decide)),o1.trans (h 1 (by decide)),
      o2.trans (h 2 (by decide)),o3.trans (h 3 (by decide))⟩
  · intro ⟨v0,v1,v2,v3⟩ j within
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact o0.symm.trans v0
    · exact o1.symm.trans v1
    · exact o2.symm.trans v2
    · exact o3.symm.trans v3

theorem payload_invalid {p : Placement} {s : Machine} {base input output : Address} {bytes : List (BitVec 8)}
    (h : TextSnapshot p s base input output bytes) (bad : ¬ inputValid p s base input output) :
    payload bytes = none := by
  match bytes with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | a :: b :: c :: d :: tail =>
    simp only [payload]
    have absent : ¬ (a = 101#8 ∧ b = 110#8 ∧ c = 114#8 ∧ d = 58#8 ∧ tail.length % 4 ≠ 1) := by
      intro valid
      apply bad
      have length := h.count
      simp only [List.length_cons] at length
      exact ⟨by omega,
        (prefix_concrete h).mpr ⟨valid.1,valid.2.1,valid.2.2.1,valid.2.2.2.1⟩,
        fun eq => valid.2.2.2.2 (by rw [← show (countWord p s input).toNat - 4 = tail.length by omega]; exact eq)⟩
    rw [if_neg absent]

theorem payload_valid {p : Placement} {s : Machine} {base input output : Address} {bytes : List (BitVec 8)}
    (h : TextSnapshot p s base input output bytes) (valid : inputValid p s base input output) :
    payload bytes = (bytes.drop 4).mapM alphabet := by
  have count : 4 ≤ bytes.length := by rw [h.count]; exact valid.1
  match bytes with
  | [] | [_] | [_,_] | [_,_,_] => simp at count
  | a :: b :: c :: d :: tail =>
    have length := h.count
    simp only [List.length_cons] at length
    have ⟨v0,v1,v2,v3⟩ := (prefix_concrete h).mp valid.2.1
    have residue : tail.length % 4 ≠ 1 := fun eq => valid.2.2 (by
      rw [show (countWord p s input).toNat - 4 = tail.length by omega]
      exact eq)
    simp only [payload]
    rw [if_pos (show a = 101#8 ∧ b = 110#8 ∧ c = 114#8 ∧ d = 58#8 ∧ tail.length % 4 ≠ 1 from
      ⟨v0,v1,v2,v3,residue⟩)]
    rfl

end Discv5.ENRTextDecode.RISCV64
