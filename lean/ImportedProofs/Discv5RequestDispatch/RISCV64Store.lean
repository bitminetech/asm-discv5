import Proofs.Discv5ENREndpointRISCV64Memory
import ImportedProofs.Discv5RequestDispatch.Store
import ImportedProofs.Discv5RequestDispatch.RISCV64Sent

noncomputable section

namespace Discv5.RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}
variable {code : Address → Prop}

open ENREndpoint.RISCV64 (writeRAM writeRAM_outside)
open Reply (footprint)

structure Mapped (p : Placement) (l : Layout) (code : Address → Prop) (a : Address) (n : Nat) : Prop where
  unique : Reply.RISCV64.Unique p l code
  area : ∀ k < n, footprint l code (a+BitVec.ofNat 64 k)
  contiguous : ∀ k < n, p.physical (a+BitVec.ofNat 64 k) = p.physical a + BitVec.ofNat 64 k

private theorem lookup (s : Machine) (a : Address) (b : Nat → BitVec 8)
    (n : Nat) (small : n ≤ 8) (j : Nat) (fit : j < n) :
    ((List.range n).foldl
      (fun mem k => mem.insert (a+BitVec.ofNat 64 k).toNat (b k)) s.mem)[(a+BitVec.ofNat 64 j).toNat]? =
      some (b j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Std.ExtHashMap.getElem?_insert]
    by_cases eq : n = j
    · subst j
      simp
    · have ne : (a+BitVec.ofNat 64 n).toNat ≠ (a+BitVec.ofNat 64 j).toNat := by
        intro same
        have cancel := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp (BitVec.eq_of_toNat_eq same))
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at cancel
        contradiction
      rw [if_neg (fun test => ne (beq_iff_eq.mp test))]
      exact ih (by omega) (by omega)

theorem stored (s : Machine) (a v : Address) (n : Nat) (small : n ≤ 8)
    (b : BitVec (8*n)) (map : Mapped p l code a n)
    (agree : ∀ k < n, (b >>> (8*k)).setWidth 8 = v.extractLsb' (8*k) 8) :
    Store l code (ramView p s) (ramView p (writeRAM s (p.physical a) n b)) a n v := by
  constructor
  · intro k hk
    change ((writeRAM s (p.physical a) n b).mem[(p.physical (a+BitVec.ofNat 64 k)).toNat]?).getD 0 = _
    rw [map.contiguous k hk]
    have h := lookup s (p.physical a) (fun j => (b >>> (8*j)).setWidth 8) n small k hk
    exact (congrArg (fun u : Option (BitVec 8) => u.getD 0) h).trans (agree k hk)
  · intro q hit miss
    have h := writeRAM_outside s (p.physical a) (p.physical q) n b (by
      intro k hk eq
      exact miss k hk (map.unique q _ hit (map.area k hk) (eq.trans (map.contiguous k hk).symm)))
    exact congrArg (fun u : Option (BitVec 8) => u.getD 0) h

theorem store1 (s : Machine) (a v : Address) (map : Mapped p l code a 1) :
    Store l code (ramView p s)
      (ramView p (StoreBE.RISCV64.patchRAM s (p.physical a) (v.setWidth 8))) a 1 v := by
  have same : StoreBE.RISCV64.patchRAM s (p.physical a) (v.setWidth 8) =
      writeRAM s (p.physical a) 1 (v.setWidth 8) := by
    simp [StoreBE.RISCV64.patchRAM,writeRAM,List.range_succ]
    rw [Nat.mod_eq_of_lt (show (p.physical a).toNat < 18446744073709551616 from (p.physical a).isLt)]
  rw [same]
  apply stored s a v 1 (by decide) (v.setWidth 8) map
  intro k hk
  have : k = 0 := by omega
  subst k
  rfl

theorem store2 (s : Machine) (a v : Address) (map : Mapped p l code a 2) :
    Store l code (ramView p s)
      (ramView p (writeRAM s (p.physical a) 2 (v.setWidth 16))) a 2 v := by
  apply stored s a v 2 (by decide) (v.setWidth 16) map
  intro k hk
  change (v.setWidth 16).extractLsb' (8*k) 8 = _
  have small : k = 0 ∨ k = 1 := by omega
  rcases small with rfl|rfl <;> exact low_bits v _ _ (by decide)

theorem store4 (s : Machine) (a v : Address) (map : Mapped p l code a 4) :
    Store l code (ramView p s)
      (ramView p (writeRAM s (p.physical a) 4 (v.setWidth 32))) a 4 v := by
  apply stored s a v 4 (by decide) (v.setWidth 32) map
  intro k hk
  change (v.setWidth 32).extractLsb' (8*k) 8 = _
  have small : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases small with rfl|rfl|rfl|rfl <;> exact low_bits v _ _ (by decide)

theorem store8 (s : Machine) (a v : Address) (map : Mapped p l code a 8) :
    Store l code (ramView p s)
      (ramView p (Bucket.RISCV64.patchWord s (p.physical a) v)) a 8 v := by
  apply stored s a v 8 (by decide) v map
  intro k hk
  rfl

end Discv5.RequestDispatch.RISCV64
