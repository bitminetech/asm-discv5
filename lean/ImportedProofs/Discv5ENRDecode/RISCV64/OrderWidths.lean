import ImportedProofs.Discv5ENRDecode.RISCV64.OrderPath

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

def widthPlan (linked : LinkedImage) (l r i : Nat) : Plan :=
  if i < l then plan272 linked +++ plan282 linked
  else
    let path := plan272 linked +++ plan276 linked
    if l < r then path else path +++ plan280 linked

def widthPC (linked : LinkedImage) (l r i : Nat) :=
  if i < l then
    if i < r then linkedAddress linked + 286#64 else linkedAddress linked + 1004#64
  else if l < r then linkedAddress linked + 314#64 else linkedAddress linked + 1004#64

theorem width_ltu {x y : Addr} {j k : Nat}
    (a : x = BitVec.ofNat 64 j) (b : y = BitVec.ofNat 64 k) (hj : j ≤ 300) (hk : k ≤ 300) :
    Branch.taken .ltu x y = true ↔ j < k := by
  simp only [Branch.taken, BitVec.ult_eq_decide, decide_eq_true_eq, a, b, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (show k < 2^64 by omega)]

theorem OrderInputs.widths (o : OrderInputs u a b left right) (h : Resident linked u)
    (pc : u.pc = linkedAddress linked + 272#64) (hi : i ≤ left.length)
    (idx : u.reg 5#5 = BitVec.ofNat 64 i) :
    ∃ v, Ordered linked u (widthPlan linked left.length right.length i) v ∧
      v.reg 5#5 = BitVec.ofNat 64 i ∧ v.pc = widthPC linked left.length right.length i := by
  have first := step272 h pc
  have j := (kept272 linked u 5#5).trans idx
  have next := (values272 linked u).1
  have small := hi.trans o.bound.1
  simp only [width_ltu idx o.priorSize small o.bound.1, pc, BitVec.add_assoc, BitVec.reduceAdd] at next
  have mid := o.kept first
  by_cases l : i < left.length
  · rw [if_pos l] at next
    have second := step282 first.image next
    have branch := (values282 linked (Block.at272.out linked u)).1
    simp only [widthPlan, widthPC, if_pos l]
    refine ⟨_, first.thenPath second, (kept282 linked _ 5).trans j, branch.trans ?_⟩
    simp only [next, j, mid.keySize, Branch.taken, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show right.length < 2^64 from
        Nat.lt_of_le_of_lt o.bound.2 (by decide)), BitVec.add_assoc, BitVec.reduceAdd]
    by_cases r : i < right.length <;> simp [r]
  · rw [if_neg l] at next
    have second := step276 first.image next
    have k := (kept276 linked _ 5).trans j
    have branch := (values276 linked (Block.at272.out linked u)).1
    simp only [width_ltu mid.priorSize mid.keySize o.bound.1 o.bound.2, next,
      BitVec.add_assoc, BitVec.reduceAdd] at branch
    simp only [widthPlan, widthPC, if_neg l]
    by_cases lt : left.length < right.length
    · rw [if_pos lt] at branch
      simp only [if_pos lt]
      exact ⟨_, first.thenPath second, k, branch⟩
    · rw [if_neg lt] at branch
      simp only [if_neg lt]
      have third := step280 second.image branch
      refine ⟨_, (first.thenPath second).thenPath third, (kept280 linked _ 5).trans k,
        (values280 linked _).1.trans ?_⟩
      rw [branch, BitVec.add_assoc]; rfl

end Discv5.ENRDecode.RISCV64
