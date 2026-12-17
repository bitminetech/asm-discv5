import ImportedProofs.Discv5LookupAdvance.RISCV64Pending
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

theorem increment_index {acc : Nat} (_o : Start p base l i peers d code initial) (h : Indexed p base l i code initial (sitePC base 37) s)
    (idx : s.regs.get? .x19 = some (BitVec.ofNat 64 j.val))
    (total : s.regs.get? .x18 = some (BitVec.ofNat 64 acc)) (guard : Guard p base initial s) :
    let t := countStep base (BitVec.ofNat 64 j.val) s
    BodyReplay base (link initial) s (countStepTrace base) t ∧ Counting p base l i code initial (j.val+1) acc t ∧
      (ramView p t) = (ramView p s) := by
  obtain ⟨path,_⟩ := countStep_run guard h.pc idx
  have keep := travel_countStep s base (BitVec.ofNat 64 j.val)
  refine ⟨path,⟨keep.pins h (read_put _ _ _),?_,?_⟩,rfl⟩
  · unfold countStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advanceData,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (next_word j.val)
  · unfold countStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact total

def tallyEvents (base : Address) (l : Layout) (i : Input) (j : Fin 16) (hit : Bool) :=
  (countTrace base (lookupArea l i.lookup).base ++ probeTrace base) ++
    (pendingEvents base (candidateArea l i.lookup j).base hit ++ countStepTrace base)

theorem count_one {acc : Nat} (o : Start p base l i peers d code initial)
    (here : i.candidates[j.val]? = some cand)
    (h : Counting p base l i code initial j.val acc s)
    (data : Round l i peers (ramView p initial) d code (beginSearch i) 0 (ramView p s))
    (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 27)) ((lookupArea l i.lookup).base+48))
    (read : WordRead p (put (probeAt base l i j s) .nextPC (fallPC base 33)) ((candidateArea l i.lookup j).base+104)) :
    ∃ t, BodyReplay base (link initial) s (tallyEvents base l i j (asked cand)) t ∧
      Counting p base l i code initial (j.val+1) (counted acc cand) t ∧
      Round l i peers (ramView p initial) d code (beginSearch i) 0 (ramView p t) ∧
      (ramView p t) = (ramView p s) := by
  have early : j.val < i.candidates.length := by
    by_contra hn
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at here
    contradiction
  obtain ⟨a,cu,keep,node,gu⟩ := probe_at o h.toIndexed h.posReg data.table.header early guard grant
  have same : (ramView p (probeAt base l i j s)) = (ramView p s) := keep.data p
  have flag : (ramView p (probeAt base l i j s)).read64 ((candidateArea l i.lookup j).base+104) = cand.state := by
    rw [same]
    exact data.table.flags j cand (Nat.zero_le _) here
  obtain ⟨v,b',cv,pos,total,eq,gv⟩ := pending_read o cu node (keep.pos.trans h.posReg)
    (keep.total.trans h.totalReg) flag gu read
  obtain ⟨e,last,final⟩ := increment_index o cv pos total gv
  refine ⟨_,a.append (b'.append e),last,?_⟩
  rw [final,eq,same]
  exact ⟨data,rfl⟩

end Discv5.LookupAdvance.RISCV64
