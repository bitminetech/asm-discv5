import ImportedProofs.Discv5LookupAdvance.Plan

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

structure Progress where
  pending : Nat
  held : Nat
  free : List (Fin 32)
  prior : List (Nat × Attempt)

def Progress.log (p : Progress) := p.prior.map Prod.snd

def beginSearch (i : Input) : Progress := ⟨i.pending,0,i.free,[]⟩

def Progress.defer (p : Progress) : Progress := {p with held := p.held+1}

def Progress.issued (p : Progress) (i : Input) (pos : Nat) (c : Candidate) : Progress :=
  ⟨if p.free.isEmpty then p.pending else p.pending+1,
   if p.free.isEmpty then p.held+1 else p.held,
   p.free.tail,p.prior ++ [(pos,attempt i c p.free.head?)]⟩

def Progress.complete (p : Progress) : Prop := p.pending = 0 ∧ p.held = 0

def Progress.Fits (p : Progress) (pos : Nat) : Prop :=
  p.pending ≤ 16 ∧ p.held ≤ pos

def counted (a : Nat) (c : Candidate) := if asked c then a+1 else a

inductive Phase where
  | entry
  | active
  | count (pos acc : Nat)
  | query (pos : Nat) (p : Progress)
  | delayed (j : Fin 16) (p : Progress)
  | distance (j : Fin 16) (p : Progress) (c : Candidate)
  | pack (j : Fin 16) (p : Progress) (c : Candidate)
  | request (j : Fin 16) (p : Progress) (c : Candidate)
  | result (j : Fin 16) (p : Progress) (c : Candidate)
  | next (j : Fin 16) (p : Progress)
  | clear
  | emit
  | leave
  | done

inductive Edge (i : Input) : Phase → Op → Phase → Prop where
  | idle (off : i.active = 0) : Edge i .entry (.body .enter) .leave
  | enter (on : i.active ≠ 0) : Edge i .entry (.body .enter) .active
  | index : Edge i .active (.body .index) (.count 0 0)
  | count (j : Fin 16) (acc : Nat) (c : Candidate)
      (here : i.candidates[j.val]? = some c) (bound : acc ≤ j.val) :
      Edge i (.count j.val acc) (.body (.count j.val (asked c))) (.count (j.val+1) (counted acc c))
  | restart :
      Edge i (.count i.candidates.length i.pending) (.body .restart) (.query 0 (beginSearch i))
  | skip (j : Fin 16) (p : Progress) (c : Candidate)
      (here : i.candidates[j.val]? = some c) (old : eligible c = false) :
      Edge i (.query j.val p) (.body (.inspect j.val false)) (.next j p)
  | limit (j : Fin 16) (p : Progress) (c : Candidate)
      (here : i.candidates[j.val]? = some c) (fresh : eligible c = true)
      (cap : 3 ≤ p.pending) (fit : p.Fits j.val) :
      Edge i (.query j.val p) (.body (.inspect j.val true)) (.delayed j p)
  | defer (j : Fin 16) (p : Progress) :
      Edge i (.delayed j p) (.body .defer) (.next j p.defer)
  | select (j : Fin 16) (p : Progress) (c : Candidate)
      (here : i.candidates[j.val]? = some c) (fresh : eligible c = true)
      (cap : p.pending < 3) :
      Edge i (.query j.val p) (.body (.inspect j.val true)) (.distance j p c)
  | distance (j : Fin 16) (p : Progress) (c : Candidate) :
      Edge i (.distance j p c) (.distances j.val) (.pack j p c)
  | prepare (j : Fin 16) (p : Progress) (c : Candidate) :
      Edge i (.pack j p c) (.body .prepare) (.request j p c)
  | request (j : Fin 16) (p : Progress) (c : Candidate) :
      Edge i (.request j p c) (.request j.val (attempt i c p.free.head?) p.prior) (.result j p c)
  | result (j : Fin 16) (p : Progress) (c : Candidate) :
      Edge i (.result j p c) (.body (.result j.val (!p.free.isEmpty))) (.next j (p.issued i j.val c))
  | advance (j : Fin 16) (p : Progress) :
      Edge i (.next j p) (.body .advance) (.query (j.val+1) p)
  | running (p : Progress) (on : i.active ≠ 0) (fit : p.Fits i.candidates.length)
      (waits : ¬ p.complete) (live : ¬ (i.pending = 0 ∧ i.fresh = [])) (order : p.log = attempts i) :
      Edge i (.query i.candidates.length p) (.body .finish) .leave
  | finished (p : Progress) (on : i.active ≠ 0) (empty : p.complete)
      (retire : i.pending = 0 ∧ i.fresh = []) (quiet : p.log = []) :
      Edge i (.query i.candidates.length p) (.body .finish) .clear
  | clear : Edge i .clear (.body .clear) .emit
  | emit : Edge i .emit .done .leave
  | leave : Edge i .leave (.body .leave) .done

variable {i : Input} {pos n : Nat} {cs : List Candidate}

theorem head_at (eq : i.candidates.drop pos = c::cs) :
    i.candidates[pos]? = some c ∧ i.candidates.drop (pos+1) = cs := by
  constructor
  · have h := List.getElem?_drop (xs := i.candidates) (i := pos) (j := 0)
    rw [eq,Nat.add_zero] at h
    exact h.symm
  · rw [← List.drop_drop,eq]
    rfl

theorem count_path (valid : i.Valid) (eq : i.candidates.drop pos = cs)
    (size : pos + cs.length = i.candidates.length) (bound : n ≤ pos) :
    n + (cs.filter asked).length = i.pending →
    Path (Edge i) (.count pos n) (countOps pos cs) (.query 0 (beginSearch i)) := by
  intro total
  induction cs generalizing pos n with
  | nil =>
    simp only [List.filter_nil,List.length_nil,Nat.add_zero] at size total
    subst pos n
    exact .single .restart
  | cons c cs ih =>
    obtain ⟨here,tail⟩ := head_at eq
    have len := valid.1
    rw [List.length_cons] at size
    let j : Fin 16 := ⟨pos,by omega⟩
    refine .cons (.count j n c here bound) (ih (pos := pos+1) (n := counted n c) tail (by omega) ?_ ?_)
    · unfold counted
      split <;> omega
    · cases h : asked c <;> simp [counted,h] at total ⊢ <;> omega

end Discv5.LookupAdvance
