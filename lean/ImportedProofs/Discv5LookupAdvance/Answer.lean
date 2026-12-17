import ImportedProofs.Discv5LookupAdvance.Round

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open RequestStart (Allocated Outcome Args)

variable {l : Layout} {i : Input} {peers : Peers} {code : Word → Prop}
  {initial m n t u : Memory} {d : SendMessage.Input} {p : Progress}
  {r : Fin 16} {c : Candidate}

structure Answer (l : Layout) (i : Input) (peers : Peers) (initial : Memory)
    (d : SendMessage.Input) (code : Word → Prop) (p : Progress) (r : Fin 16)
    (c : Candidate) (t : Memory) : Prop where
  here : i.candidates[r.val]? = some c
  fresh : eligible c = true
  step : ∃ n, Round l i peers initial d code p r.val n ∧
    Outcome l (parameters l i r c) (selectedInput l i peers initial d p r) (loan l code) n t

theorem returned_zero (g : Space l d code) (free : List (Fin 32)) :
    returned l free = 0 ↔ free = [] := by
  cases free with
  | nil => simp [returned]
  | cons j xs => simp [returned]; exact record_nonzero g.valid j.isLt

theorem Answer.commit (h : Answer l i peers initial d code p r c t)
    (change : if p.free.isEmpty then u = t else Marked l (loan l code) i.lookup r t u) :
    Round l i peers initial d code (p.issued i r.val c) (r.val+1) u := by
  obtain ⟨n,prior,run⟩ := h.step
  have before := (prior.select h.here).1
  obtain ⟨_,next,stable,caseOf⟩ := consume before run
  have rest := prior.table.keep (stable i.lookup)
  let f := feed l i peers initial d p.prior
  let a := parameters l i r c
  let data := selectedInput l i peers initial d p r
  let after := feed l i peers initial d (p.issued i r.val c).prior
  have update : after = advanceFeed l i peers f (r.val,trial i p c) := by
    simp only [after,feed,Progress.issued,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl
  have id := prior.index.1
  have seq := prior.index.2
  have temp : Temporary l code n n := fun _ _ _ => rfl
  rcases caseOf with ⟨empty,save⟩|⟨j,head,allocated⟩
  · have eq : u = t := by simpa only [empty,List.isEmpty_nil,if_true] using change
    subst u
    have feedEq : after = {f with transport := data} := by
      rw [update]
      simp only [advanceFeed,trial,attempt,empty,List.head?_nil,slot_val]
      rfl
    have unchanged : Unchanged l n t := fun q hit =>
      save q (before.space.data hit).1 (before.space.data hit).2.1
    have current := prior.index.stable unchanged before.space.valid
    have dataEq : after.transport = nextInput l a data n p.free := by rw [feedEq,empty]; rfl
    refine ⟨?_,?_,rest.skip,.issue p r c h.here h.fresh prior.history temp
      (.inl ⟨empty,before.room.full.mpr empty,save,rfl⟩)⟩
    · change StateAt l after.transport _ p.free.tail t
      rw [dataEq]
      exact next
    · change Current l t after
      rw [feedEq]
      exact ⟨current.1,current.2⟩
  · have ok : p.free.isEmpty = false := by
      cases eq : p.free <;> simp [eq] at head ⊢
    have marked : Marked l (loan l code) i.lookup r t u := by
      simpa only [ok,Bool.false_eq_true,if_false] using change
    have feedEq : after =
        ⟨NodesPack.after (RequestStart.packet l a data n),RequestStart.next l n,f.sequence⟩ := by
      rw [update]
      simp only [advanceFeed,trial,attempt,head,requestArgs,slot_val]
      unfold RequestStart.packet RequestStart.message RequestStart.next
      rw [id,seq]
      rfl
    have dataEq : after.transport = nextInput l a data n p.free := by
      rw [feedEq]
      cases eq : p.free with
      | nil => simp [eq] at head
      | cons => rfl
    have current : Current l t after := by
      rw [feedEq]
      exact ⟨allocated.counter,(allocated_epoch allocated).trans seq⟩
    have patch := marked.lookup next.space
    refine ⟨?_,current.lookup patch next.space,marked.next next.space rest,
      .issue p r c h.here h.fresh prior.history temp (.inr ⟨j,head,allocated,marked⟩)⟩
    change StateAt l after.transport _ p.free.tail u
    rw [dataEq]
    exact patch.preserved next

end Discv5.LookupAdvance
