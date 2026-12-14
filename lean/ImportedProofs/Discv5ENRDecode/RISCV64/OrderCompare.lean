import ImportedProofs.Discv5ENRDecode.RISCV64.OrderWidths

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

theorem byte_lt {m : Memory} {x y : UInt8} (hx : m.read8 a = x.toBitVec) (hy : m.read8 b = y.toBitVec) :
    Branch.taken .ltu (Width.load .byte m a) (Width.load .byte m b) = true ↔ x < y := by
  simp only [Branch.taken, BitVec.ult_eq_decide, decide_eq_true_eq, Width.load, hx, hy]
  change _ ↔ x.toNat < y.toNat
  simp

def comparePlan (linked : LinkedImage) (a b : Addr) (i : Nat) (x y : UInt8) : Plan :=
  let first := plan286 linked a b i
  if x < y then first else
    let second := first +++ plan306 linked
    if y < x then second else second +++ plan310 linked

theorem OrderInputs.compare (o : OrderInputs u a b left right) (h : Resident linked u)
    (pc : u.pc = linkedAddress linked + 286#64) (idx : u.reg 5#5 = BitVec.ofNat 64 i)
    (l : i < left.length) (r : i < right.length) :
    ∃ v, Ordered linked u (comparePlan linked a b i left[i] right[i]) v ∧
      (if left[i] = right[i] then v.pc = linkedAddress linked + 272#64 ∧
        v.reg 5#5 = BitVec.ofNat 64 (i + 1)
       else v.pc = if left[i] < right[i] then linkedAddress linked + 314#64
         else linkedAddress linked + 1004#64) := by
  obtain ⟨gl, hl⟩ := o.lhs i l
  obtain ⟨gr, hr⟩ := o.rhs i r
  have exec := ready286 h pc (by rw [o.previous, idx]; exact gl) (by rw [o.current, idx]; exact gr)
  obtain ⟨firstPC, mem, x, y⟩ := values286 linked u
  have first : Ordered linked u (plan286 linked a b i) (Block.at286.out linked u) := by
    refine ⟨exec.follows rfl ?_, exec.loaded, mem, fun k _ f g => kept286 linked u k f g⟩
    rw [trace286, pc, o.previous, o.current, idx]; simp [plan286, BitVec.add_assoc]
  simp only [pc, o.previous, o.current, idx, byte_lt hl hr, BitVec.add_assoc, BitVec.reduceAdd] at firstPC
  by_cases lt : left[i] < right[i]
  · have ne : left[i] ≠ right[i] := by
      intro same
      rw [same] at lt
      exact Nat.lt_irrefl right[i].toNat lt
    simp only [comparePlan, if_pos lt, if_neg ne]
    exact ⟨_, first, firstPC.trans (if_pos lt)⟩
  rw [if_neg lt] at firstPC
  have second := step306 first.image firstPC
  have next := (values306 linked (Block.at286.out linked u)).1
  simp only [firstPC, y, x, o.previous, o.current, idx, byte_lt hr hl,
    BitVec.add_assoc, BitVec.reduceAdd] at next
  by_cases gt : right[i] < left[i]
  · have ne : left[i] ≠ right[i] := by
      intro same
      rw [same] at gt
      exact Nat.lt_irrefl right[i].toNat gt
    simp only [comparePlan, if_neg lt, if_pos gt, if_neg ne]
    exact ⟨_, first.thenPath second, next.trans (if_pos gt)⟩
  have eq : left[i] = right[i] := by
    apply UInt8.toNat_inj.mp
    exact Nat.le_antisymm (Nat.le_of_not_lt gt) (Nat.le_of_not_lt lt)
  rw [if_neg gt] at next
  have third := step310 second.image next
  simp only [comparePlan, if_neg lt, if_neg gt, if_pos eq]
  obtain ⟨back, _, advanced⟩ := values310 linked (Block.at306.out linked (Block.at286.out linked u))
  refine ⟨_, (first.thenPath second).thenPath third, back.trans ?_, advanced.trans ?_⟩
  · rw [next, BitVec.add_assoc, BitVec.add_assoc]; rfl
  · rw [kept306, kept286 linked _ 5#5 (by decide) (by decide), idx, BitVec.ofNat_add]

end Discv5.ENRDecode.RISCV64
