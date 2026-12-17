import ImportedProofs.Discv5LookupAdvance.Edges

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {i : Input} {pos : Nat} {cs : List Candidate} {p : Progress}

theorem query_path (valid : i.Valid) (eq : i.candidates.drop pos = cs)
    (size : pos + cs.length = i.candidates.length) (fit : p.Fits pos) :
    ∃ q, Path (Edge i) (.query pos p) (queryOps i pos p.pending p.free p.prior cs)
      (.query i.candidates.length q) ∧
      q.Fits i.candidates.length ∧
      (q.complete ↔ p.complete ∧ cs.filter eligible = []) ∧
      q.log = p.log ++ visit i p.pending p.free cs := by
  induction cs generalizing pos p with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at size
    subst pos
    exact ⟨p,.nil _,fit,by simp,by simp [visit]⟩
  | cons c cs ih =>
    obtain ⟨here,tail⟩ := head_at eq
    have len := valid.1
    rw [List.length_cons] at size
    let j : Fin 16 := ⟨pos,by omega⟩
    have next := fun {q : Progress} => ih (pos := pos+1) (p := q) tail (by omega)
    have bounded := fit.1
    have deferred := fit.2
    cases fresh : eligible c with
    | false =>
      obtain ⟨q,path,bound,stop,calls⟩ := next (q := p) ⟨bounded,by omega⟩
      refine ⟨q,?_,bound,?_,?_⟩
      · rw [queryOps,fresh]
        exact .cons (.skip j p c here fresh) (.cons (.advance j p) path)
      · simpa [fresh] using stop
      · simpa [visit,Progress.log,fresh] using calls
    | true =>
      by_cases cap : p.pending < 3
      · have more : (p.issued i pos c).Fits (pos+1) := by
          unfold Progress.Fits Progress.issued
          dsimp only
          split <;> constructor <;> omega
        obtain ⟨q,path,bound,stop,calls⟩ := next more
        refine ⟨q,?_,bound,?_,?_⟩
        · rw [queryOps,fresh,if_pos rfl,if_pos cap]
          exact .cons (.select j p c here fresh cap)
            (.cons (.distance j p c) (.cons (.prepare j p c)
              (.cons (.request j p c) (.cons (.result j p c)
                (.cons (.advance j (p.issued i pos c)) path)))))
        · have no : ¬ (p.issued i pos c).complete := by
            unfold Progress.complete Progress.issued
            dsimp only
            split <;> omega
          simp [stop,no,fresh]
        · simpa [visit,Progress.log,fresh,cap,Progress.issued,List.append_assoc] using calls
      · have more : p.defer.Fits (pos+1) := ⟨bounded,Nat.succ_le_succ deferred⟩
        obtain ⟨q,path,bound,stop,calls⟩ := next more
        refine ⟨q,?_,bound,?_,?_⟩
        · rw [queryOps,fresh,if_pos rfl,if_neg cap]
          exact .cons (.limit j p c here fresh (Nat.le_of_not_gt cap) fit)
            (.cons (.defer j p) (.cons (.advance j p.defer) path))
        · have no : ¬ p.defer.complete := fun h => Nat.succ_ne_zero _ h.2
          simp [stop,no,fresh]
        · simpa [visit,Progress.log,fresh,cap,Progress.defer] using calls

theorem program_path (i : Input) (valid : i.Valid) :
    Path (Edge i) .entry (route i) .done := by
  unfold route
  split
  · rename_i off
    exact .cons (.idle off) (.single .leave)
  rename_i on
  have initial : (beginSearch i).Fits 0 :=
    ⟨Nat.le_trans (List.length_filter_le _ _) valid.1,Nat.le_refl _⟩
  have count := count_path (pos := 0) (n := 0) valid (List.drop_zero)
    (Nat.zero_add _) (by decide) (Nat.zero_add _)
  obtain ⟨q,search,fit,stop,calls⟩ := query_path valid List.drop_zero (Nat.zero_add _) initial
  have opening : Path (Edge i) .entry [.body .enter,.body .index] (.count 0 0) :=
    .cons (.enter on) (.single .index)
  have order : q.log = attempts i := calls.trans (visit_exact i)
  have finish : q.complete ↔ i.pending = 0 ∧ i.fresh = [] := by
    simpa only [beginSearch,Progress.complete,and_true,Input.fresh] using stop
  apply Path.append _ (.single .leave)
  split
  · rename_i ready
    have quiet : q.log = [] := by simp [order,attempts,ready.2,trials]
    exact ((opening.append count).append search).append
      (.cons (.finished q on (finish.mpr ready) ready quiet) (.cons .clear (.single .emit)))
  · rename_i live
    exact ((opening.append count).append search).append
      (.single (.running q on fit (fun h => live (finish.mp h)) live order))

end Discv5.LookupAdvance
