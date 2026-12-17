import ImportedProofs.Discv5LookupAdvance.RISCV64Reset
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

def inspectEvents (base : Address) (l : Layout) (i : Input) (j : Fin 16) (fresh : Bool) :=
  ((askTrace base (lookupArea l i.lookup).base ++ seekTrace base) ++
    nonzeroTrace base (candidateArea l i.lookup j).base) ++ (if fresh then limitTrace base else [])

theorem capacity (_o : Start p base l i peers d code initial)
    (focus : Focus p base l i code initial j progress (sitePC base 49) s)
    (gv : Guard p base initial s) :
    ∃ t, BodyReplay base (link initial) s (limitTrace base) t ∧
      Focus p base l i code initial j progress (sitePC base (limitNext (BitVec.ofNat 64 progress.pending))) t ∧
      (ramView p t) = (ramView p s) := by
  obtain ⟨last,_⟩ := limit_run gv focus.pc focus.totalReg
  have finish := travel_limitState s base (BitVec.ofNat 64 progress.pending)
  refine ⟨_,last,⟨finish.search focus.toSearching (read_put _ _ _),?_⟩,rfl⟩
  unfold limitState branchState
  rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
    advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  exact focus.atNode

theorem read_mark (_o : Start p base l i peers d code initial)
    (cu : Indexed p base l i code initial (sitePC base 47) t)
    (node : t.regs.get? .x20 = some (candidateArea l i.lookup j).base) (gu : Guard p base initial t)
    (keep : Steady s t)
    (h : Searching p base l i code initial j.val progress (sitePC base 41) s)
    (here : i.candidates[j.val]? = some cand)
    (data : Round l i peers (ramView p initial) d code progress j.val (ramView p s))
    (read : WordRead p (put t .nextPC (fallPC base 47)) ((candidateArea l i.lookup j).base+104)) :
    ∃ v, BodyReplay base (link initial) t (nonzeroTrace base (candidateArea l i.lookup j).base) v ∧
      Focus p base l i code initial j progress (sitePC base (nonzeroNext cand.state)) v ∧
      Guard p base initial v ∧ Round l i peers (ramView p initial) d code progress j.val (ramView p v) ∧
      (ramView p v) = (ramView p s) := by
  have same := keep.data p
  have flag : (ramView p t).read64 ((candidateArea l i.lookup j).base+104) = cand.state := by
    rw [same]
    exact data.table.flags j cand (Nat.le_refl _) here
  have word : mappedBytes (view p t) ((candidateArea l i.lookup j).base+104#64) 8 = cand.state := by
    rw [← view_word]
    exact flag
  obtain ⟨step,kept⟩ := nonzero_run gu cu.pc node read word
  let v := nonzeroState base cand.state t
  have st := keep.trans (travel_nonzeroState t base cand.state)
  have focus : Focus p base l i code initial j progress (sitePC base (nonzeroNext cand.state)) v := by
    refine ⟨st.search h (read_put _ _ _),?_⟩
    unfold v nonzeroState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact node
  have gv : Guard p base initial v := fun w k m => gu w (kept.trans k) m
  have facts : Round l i peers (ramView p initial) d code progress j.val (ramView p v) := by
    rw [st.data p]
    exact data
  exact ⟨v,step,focus,gv,facts,st.data p⟩

theorem inspect (o : Start p base l i peers d code initial)
    (here : i.candidates[j.val]? = some cand)
    (h : Searching p base l i code initial j.val progress (sitePC base 41) s)
    (data : Round l i peers (ramView p initial) d code progress j.val (ramView p s))
    (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48))
    (read : WordRead p (put (seekAt base l i j s) .nextPC (fallPC base 47)) ((candidateArea l i.lookup j).base+104)) :
    ∃ t, BodyReplay base (link initial) s (inspectEvents base l i j (eligible cand)) t ∧
      Focus p base l i code initial j progress (sitePC base (if eligible cand then limitNext (BitVec.ofNat 64 progress.pending) else 67)) t ∧
      Round l i peers (ramView p initial) d code progress j.val (ramView p t) ∧
      (ramView p t) = (ramView p s) := by
  have early : j.val < i.candidates.length := by
    by_contra hn
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at here
    contradiction
  obtain ⟨a,cu,keep,node,gu⟩ := seek_at o h.toIndexed h.posReg data.table.header early guard grant
  obtain ⟨v,step,focus,gv,facts⟩ := read_mark o cu node gu keep h here data read
  have target : nonzeroNext cand.state = if eligible cand then 49 else 67 := by
    simp [nonzeroNext,eligible]
  rw [target] at focus
  unfold inspectEvents
  cases eq : eligible cand with
  | false =>
    simp only [eq,Bool.false_eq_true,if_false,List.append_nil] at focus ⊢
    exact ⟨v,a.append step,focus,facts⟩
  | true =>
    simp only [eq,if_true] at focus ⊢
    obtain ⟨t,last,ct,mem⟩ := capacity o focus gv
    refine ⟨t,(a.append step).append last,ct,?_⟩
    rw [mem]
    exact facts

end Discv5.LookupAdvance.RISCV64
