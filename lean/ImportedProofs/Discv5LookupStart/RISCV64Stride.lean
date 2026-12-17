import ImportedProofs.Discv5LookupStart.RISCV64Inspect
noncomputable section

namespace Discv5.LookupStart.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def lookupPC (n : Nat) : SiteIndex := if n = 4 then 26 else 21

theorem lookupPC_next (bound : n < 4) :
    loopTarget (BitVec.ofNat 64 (4-n)) = lookupPC (n+1) := by
  have cmp : (BitVec.ofNat 64 (4-n)) = 1#64 ↔ n+1 = 4 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change 4-n = 1 ↔ _
    omega
  simp only [lookupPC,loopTarget,cmp]

theorem advance_next (_o : Start p base l i book d code initial) (bound : n < 4)
    (h : Search p base l code initial n (sitePC base 23) s)
    (guard : Guard p base initial s) :
    let t := advanced base (pointer l n) (BitVec.ofNat 64 (4-n)) s
    BodyReplay base (link initial) s (advanceTrace base) t ∧
      Search p base l code initial (n+1) (sitePC base (lookupPC (n+1))) t ∧
      (ramView p t) = (ramView p s) := by
  have path := (advance_run guard h.pc h.loc h.count).1
  have move := travel_advanced s base (pointer l n) (BitVec.ofNat 64 (4-n))
  have pins := move.pins h.toPinned (u := sitePC base (loopTarget (BitVec.ofNat 64 (4-n)))) (read_put _ _ _)
  rw [lookupPC_next bound] at pins
  have ptr : (pointer l n)+1848 = pointer l (n+1) := by
    unfold pointer
    rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,BitVec.ofNat_add (n := 64) (_+_) 1848,← BitVec.add_assoc]
    rfl
  have dec : (BitVec.ofNat 64 (4-n))-1#64 = BitVec.ofNat 64 (4-(n+1)) := by
    have num : 4-n = 4-(n+1)+1 := by omega
    rw [num,BitVec.ofNat_add,BitVec.add_sub_cancel]
  refine ⟨path,⟨pins,?_,?_⟩,move.data p⟩
  ·
    unfold advanced branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some ptr
  ·
    unfold advanced branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some dec

def nodesPC (n : Nat) : SiteIndex := if n = 442 then 55 else 45

theorem nodesPC_next (bound : n < 442) :
    memberTarget (BitVec.ofNat 64 (442-n)) = nodesPC (n+1) := by
  have cmp : (BitVec.ofNat 64 (442-n)) = 1#64 ↔ n+1 = 442 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change 442-n = 1 ↔ _
    omega
  simp only [nodesPC,memberTarget,cmp]

theorem step_next (_o : Start p base l i book d code initial) (bound : n < 442)
    (h : Scan p base l code initial k n (sitePC base 52) s)
    (guard : Guard p base initial s) :
    let t := stepped base (memberArea l n).base (BitVec.ofNat 64 (442-n)) s
    BodyReplay base (link initial) s (stepTrace base) t ∧
      Scan p base l code initial k (n+1) (sitePC base (nodesPC (n+1))) t ∧
      (ramView p t) = (ramView p s) := by
  have path := (step_run guard h.pc h.node h.count).1
  obtain ⟨move,loc⟩ := travel_stepped s base (memberArea l n).base (BitVec.ofNat 64 (442-n))
  have pins := move.pins h.toPinned (u := sitePC base (memberTarget (BitVec.ofNat 64 (442-n)))) (read_put _ _ _)
  rw [nodesPC_next bound] at pins
  have ptr : (memberArea l n).base+448 = (memberArea l (n+1)).base := by
    change l.state + BitVec.ofNat 64 (2096+448*n) + 448 = l.state + BitVec.ofNat 64 (2096+448*(n+1))
    rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,BitVec.ofNat_add (n := 64) (_+_) 448,← BitVec.add_assoc]
    rfl
  have dec : (BitVec.ofNat 64 (442-n))-1#64 = BitVec.ofNat 64 (442-(n+1)) := by
    have num : 442-n = 442-(n+1)+1 := by omega
    rw [num,BitVec.ofNat_add,BitVec.add_sub_cancel]
  refine ⟨path,⟨⟨pins,loc.trans h.loc⟩,?_,?_⟩,move.data p⟩
  ·
    unfold stepped branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some ptr
  ·
    unfold stepped branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some dec

end Discv5.LookupStart.RISCV64
