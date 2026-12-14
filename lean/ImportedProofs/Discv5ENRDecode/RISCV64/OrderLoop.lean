import ImportedProofs.Discv5ENRDecode.RISCV64.OrderCompare

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable {linked : LinkedImage} {u v t : CPU} {p q : Plan} {a b : Addr} {i : Nat} {left right : List UInt8}

def orderPlan (linked : LinkedImage) (a b : Addr) (left right : List UInt8) (i : Nat) : Plan :=
  let w := widthPlan linked left.length right.length i
  if l : i < left.length then
    if r : i < right.length then
      let c := w +++ comparePlan linked a b i left[i] right[i]
      if left[i] = right[i] then c +++ orderPlan linked a b left right (i + 1) else c
    else w
  else w
termination_by left.length - i

theorem OrderInputs.loop {u : CPU} (o : OrderInputs u a b left right) (h : Resident linked u)
    (pc : u.pc = linkedAddress linked + 272#64) (i : Nat) (hi : i ≤ left.length)
    (idx : u.reg 5#5 = BitVec.ofNat 64 i) :
    ∃ v, Ordered linked u (orderPlan linked a b left right i) v ∧
      v.pc = if left.drop i < right.drop i then linkedAddress linked + 314#64
        else linkedAddress linked + 1004#64 := by
  obtain ⟨v, widths, kept, target⟩ := o.widths h pc hi idx
  rw [orderPlan]
  unfold widthPC at target
  by_cases l : i < left.length
  · rw [if_pos l] at target
    rw [dif_pos l, List.drop_eq_getElem_cons l]
    by_cases r : i < right.length
    · rw [if_pos r] at target
      rw [dif_pos r, List.drop_eq_getElem_cons r]
      obtain ⟨t, comp, done⟩ := (o.kept widths).compare widths.image target kept l r
      have path := widths.thenPath comp
      by_cases eq : left[i] = right[i]
      · rw [if_pos eq] at done
        simp only [if_pos eq]
        obtain ⟨z, tail, last⟩ := (o.kept path).loop path.image done.1 (i + 1) (by omega) done.2
        refine ⟨_, path.thenPath tail, ?_⟩
        have irr : ¬right[i] < right[i] := Nat.lt_irrefl right[i].toNat
        simpa only [List.cons_lt_cons_iff, eq, irr, true_and, false_or] using last
      · rw [if_neg eq] at done
        simp only [if_neg eq]
        refine ⟨_, path, ?_⟩
        simpa only [List.cons_lt_cons_iff, eq, false_and, or_false] using done
    · rw [if_neg r] at target
      rw [dif_neg r, List.drop_eq_nil_of_le (Nat.le_of_not_gt r)]
      exact ⟨_, widths, by simpa using target⟩
  · rw [if_neg l] at target
    rw [dif_neg l, List.drop_eq_nil_of_le (Nat.le_of_not_gt l)]
    refine ⟨_, widths, ?_⟩
    by_cases r : i < right.length
    · rw [List.drop_eq_getElem_cons r, if_pos (List.nil_lt_cons _ _)]
      exact target.trans (if_pos (by omega))
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt r)]
      simpa [show ¬left.length < right.length by omega] using target
termination_by left.length - i

end Discv5.ENRDecode.RISCV64
