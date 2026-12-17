import ImportedProofs.Discv5LookupAdvance.ARM64Reset
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def inspectEvents (base : Address) (l : Layout) (i : Input) (j : Fin 16) (fresh : Bool) :=
  ((askTrace base (lookupArea l i.lookup).base ++ seekTrace base) ++
    nonzeroTrace base (candidateArea l i.lookup j).base) ++ (if fresh then limitTrace base else [])

theorem capacity (o : Start l i peers d code initial)
    (focus : Focus l i code initial j progress (sitePC initial.pc 44) s)
    (gv : Guard initial s) :
    ∃ t, Replay initial.pc (continuation initial) s (limitTrace initial.pc) t ∧
      Focus l i code initial j progress (sitePC initial.pc (limitNext (BitVec.ofNat 64 progress.pending))) t ∧
      t.mem = s.mem := by
  obtain ⟨last,ct⟩ := limit_run o.entry (focus.toPinned.cursor o gv) focus.totalReg
  have finish := travel_limitState s initial.pc (BitVec.ofNat 64 progress.pending)
  refine ⟨_,last,⟨finish.search focus.toSearching ct.pc,?_⟩,rfl⟩
  exact focus.atNode

theorem read_mark (o : Start l i peers d code initial)
    (cu : Indexed l i code initial (sitePC initial.pc 41) t)
    (node : t.readReg64 (.gpr 22) = (candidateArea l i.lookup j).base) (gu : Guard initial t)
    (keep : Steady s t)
    (h : Searching l i code initial j.val progress (sitePC initial.pc 35) s)
    (here : i.candidates[j.val]? = some cand)
    (data : Round l i peers initial.mem d code progress j.val s.mem)
    (read : t.mem.canRead ((candidateArea l i.lookup j).base+104) 8 = true) :
    ∃ v, Replay initial.pc (continuation initial) t (nonzeroTrace initial.pc (candidateArea l i.lookup j).base) v ∧
      Focus l i code initial j progress (sitePC initial.pc (nonzeroNext cand.state)) v ∧
      Guard initial v ∧ Round l i peers initial.mem d code progress j.val v.mem ∧
      v.mem = s.mem := by
  have same := keep.data
  have flag : t.mem.read64 ((candidateArea l i.lookup j).base+104) = cand.state := by
    rw [same]
    exact data.table.flags j cand (Nat.le_refl _) here
  obtain ⟨step,cv⟩ := nonzero_run o.entry (cu.toPinned.cursor o gu) node read flag
  let v := nonzeroState initial.pc cand.state t
  have st := keep.trans (travel_nonzeroState t initial.pc cand.state)
  have focus : Focus l i code initial j progress (sitePC initial.pc (nonzeroNext cand.state)) v := by
    refine ⟨st.search h cv.pc,?_⟩
    exact node
  have gv : Guard initial v := gu
  have facts : Round l i peers initial.mem d code progress j.val v.mem := by
    rw [st.data]
    exact data
  exact ⟨v,step,focus,gv,facts,st.data⟩

theorem inspect (o : Start l i peers d code initial)
    (here : i.candidates[j.val]? = some cand)
    (h : Searching l i code initial j.val progress (sitePC initial.pc 35) s)
    (data : Round l i peers initial.mem d code progress j.val s.mem)
    (guard : Guard initial s)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true)
    (read : (seekAt initial.pc l i j s).mem.canRead ((candidateArea l i.lookup j).base+104) 8 = true) :
    ∃ t, Replay initial.pc (continuation initial) s (inspectEvents initial.pc l i j (eligible cand)) t ∧
      Focus l i code initial j progress (sitePC initial.pc (if eligible cand then limitNext (BitVec.ofNat 64 progress.pending) else 62)) t ∧
      Round l i peers initial.mem d code progress j.val t.mem ∧
      t.mem = s.mem := by
  have early : j.val < i.candidates.length := by
    by_contra hn
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at here
    contradiction
  obtain ⟨a,cu,keep,node,gu⟩ := seek_at o h.toIndexed h.posReg data.table.header early guard grant
  obtain ⟨v,step,focus,gv,facts⟩ := read_mark o cu node gu keep h here data read
  have target : nonzeroNext cand.state = if eligible cand then 44 else 62 := by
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

end Discv5.LookupAdvance.ARM64
