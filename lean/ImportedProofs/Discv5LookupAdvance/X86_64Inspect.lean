import ImportedProofs.Discv5LookupAdvance.X86_64Reset
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def inspectEvents (base : Address) (l : Layout) (i : Input) (j : Fin 16) (fresh : Bool) :=
  ((askTrace base (lookupArea l i.lookup).base ++ seekTrace base) ++
    nonzeroTrace base (candidateArea l i.lookup j).base) ++ (if fresh then limitTrace base else [])

theorem capacity (o : Start l i peers d code initial)
    (focus : Focus l i code initial j progress (sitePC initial.rip 38) s)
    (gv : Guard initial s) :
    ∃ t, Replay initial.rip (continuation initial) s (limitTrace initial.rip) t ∧
      Focus l i code initial j progress (sitePC initial.rip (limitNext (BitVec.ofNat 64 progress.pending))) t ∧
      (byteView t.mem) = (byteView s.mem) := by
  obtain ⟨last,ct⟩ := limit_run o.entry (focus.toPinned.cursor o gv) focus.totalReg (o.valid 56)
  have finish := travel_limitState s initial.rip (BitVec.ofNat 64 progress.pending)
  refine ⟨_,last,⟨finish.search focus.toSearching ct.pc,?_⟩,rfl⟩
  exact focus.atNode

theorem read_mark (o : Start l i peers d code initial)
    (cu : Indexed l i code initial (sitePC initial.rip 36) t)
    (node : t.regs.r13 = (candidateArea l i.lookup j).base) (gu : Guard initial t)
    (keep : Steady s t)
    (h : Searching l i code initial j.val progress (sitePC initial.rip 32) s)
    (here : i.candidates[j.val]? = some cand)
    (data : Round l i peers (byteView initial.mem) d code progress j.val (byteView s.mem)) :
    ∃ v, Replay initial.rip (continuation initial) t (nonzeroTrace initial.rip (candidateArea l i.lookup j).base) v ∧
      Focus l i code initial j progress (sitePC initial.rip (nonzeroNext cand.state)) v ∧
      Guard initial v ∧ Round l i peers (byteView initial.mem) d code progress j.val (byteView v.mem) ∧
      (byteView v.mem) = (byteView s.mem) := by
  have same := keep.data
  have flag : (byteView t.mem).read64 ((candidateArea l i.lookup j).base+104) = cand.state := by
    rw [same]
    exact data.table.flags j cand (Nat.le_refl _) here
  have word : t.mem.readSize .q ((candidateArea l i.lookup j).base+104#64) = cand.state := by
    rw [byteView_read64]
    exact flag
  obtain ⟨step,cv⟩ := nonzero_run o.entry (cu.toPinned.cursor o gu) node word (o.valid 57)
  let v := nonzeroState initial.rip cand.state t
  have st := keep.trans (travel_nonzeroState t initial.rip cand.state)
  have focus : Focus l i code initial j progress (sitePC initial.rip (nonzeroNext cand.state)) v := by
    refine ⟨st.search h cv.pc,?_⟩
    exact node
  have gv : Guard initial v := trivial
  have facts : Round l i peers (byteView initial.mem) d code progress j.val (byteView v.mem) := by
    rw [st.data]
    exact data
  exact ⟨v,step,focus,gv,facts,st.data⟩

theorem inspect (o : Start l i peers d code initial)
    (here : i.candidates[j.val]? = some cand)
    (h : Searching l i code initial j.val progress (sitePC initial.rip 32) s)
    (data : Round l i peers (byteView initial.mem) d code progress j.val (byteView s.mem))
    (guard : Guard initial s) :
    ∃ t, Replay initial.rip (continuation initial) s (inspectEvents initial.rip l i j (eligible cand)) t ∧
      Focus l i code initial j progress (sitePC initial.rip (if eligible cand then limitNext (BitVec.ofNat 64 progress.pending) else 57)) t ∧
      Round l i peers (byteView initial.mem) d code progress j.val (byteView t.mem) ∧
      (byteView t.mem) = (byteView s.mem) := by
  have early : j.val < i.candidates.length := by
    by_contra hn
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at here
    contradiction
  obtain ⟨a,cu,keep,node,gu⟩ := seek_at o h.toIndexed h.posReg data.table.header early guard
  obtain ⟨v,step,focus,gv,facts⟩ := read_mark o cu node gu keep h here data
  have target : nonzeroNext cand.state = if eligible cand then 38 else 57 := by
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

end Discv5.LookupAdvance.X86_64
