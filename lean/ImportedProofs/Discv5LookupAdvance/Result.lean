import ImportedProofs.Discv5LookupAdvance.Close

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Crypto.Baseline (Region)
open NodesSend (nested)

def outputArea (l : Layout) (i : Input) : Region :=
  ⟨l.actions.base + BitVec.ofNat 64 (24+i.used),56⟩

def usedArea (l : Layout) : Region := ⟨l.actions.base+16,8⟩

def completion (i : Input) :=
  EmitDone.reference i.capacity i.used (targetByte i.target) i.found

structure Published (l : Layout) (i : Input) (r : EmitDone.Record) (t : Memory) : Prop where
  used : t.read64 (usedArea l).base = BitVec.ofNat 64 r.reservation.usedAfter
  header : ∀ j < 16, t.read8 ((outputArea l i).base+BitVec.ofNat 64 j) = r.reservation.byte j
  target : ∀ j < 32, t.read8 ((outputArea l i).base+16+BitVec.ofNat 64 j) = r.target j
  found : t.read64 ((outputArea l i).base+48) = r.found

def Publication (l : Layout) (i : Input) (code : Word → Prop) (m n : Memory) :=
  match completion i with
  | none => Temporary l code m n
  | some r => Published l i r n ∧
      ∀ q, footprint l code q → ¬nested l q → ¬(outputArea l i).Contains q →
        ¬(usedArea l).Contains q → n.read8 q = m.read8 q

structure Closing (l : Layout) (i : Input) (d : SendMessage.Input) (code : Word → Prop)
    (initial m : Memory) : Prop where
  onFlag : i.active ≠ 0
  quiet : i.pending = 0 ∧ i.fresh = []
  stable : Unchanged l initial m
  state : StateAt l d (loan l code) i.free m
  header : Header l i m
  capacity : d.capacity = i.capacity
  used : d.used = i.used

structure Emitting (l : Layout) (i : Input) (d : SendMessage.Input) (code : Word → Prop)
    (initial n : Memory) : Prop where
  ready : ReadyDone l i d code n
  change : ∃ m, Closing l i d code initial m ∧ Closed l code i.lookup m n

inductive Outcome (l : Layout) (i : Input) (peers : Peers) (d : SendMessage.Input)
    (code : Word → Prop) (initial t : Memory) : Result → Prop where
  | idle (same : Unchanged l initial t) : Outcome l i peers d code initial t .idle
  | running (p : Progress) (path : Round l i peers initial d code p i.candidates.length t)
      (waits : ¬ p.complete) : Outcome l i peers d code initial t (.running p.log)
  | done {m n} (endState : Emitting l i d code initial m)
      (setup : Temporary l code m n) (publish : Publication l i code n t) :
      Outcome l i peers d code initial t (.done (completion i))

variable {l : Layout} {i : Input} {peers : Peers} {code : Word → Prop}
  {initial m n t : Memory} {d : SendMessage.Input} {p : Progress}

theorem Round.closing (path : Round l i peers initial d code p i.candidates.length m)
    (onFlag : i.active ≠ 0) (quiet : i.pending = 0 ∧ i.fresh = []) (order : p.log = [])
    (start : StateAt l d (loan l code) i.free initial)
    (capacity : d.capacity = i.capacity) (used : d.used = i.used) :
    Closing l i d code initial m := by
  have empty : p.prior = [] := List.map_eq_nil_iff.mp order
  have same := path.history.empty empty start.space
  exact ⟨onFlag,quiet,same,same.next start,path.table.header,capacity,used⟩

theorem Closing.clear (h : Closing l i d code initial m) (write : Closed l code i.lookup m n) :
    Emitting l i d code initial n :=
  ⟨write.next h.state h.header h.capacity h.used,m,h,write⟩

theorem Round.running (h : Round l i peers initial d code p i.candidates.length t)
    (onFlag : i.active ≠ 0) (waits : ¬p.complete) (live : ¬(i.pending = 0 ∧ i.fresh = []))
    (order : p.log = attempts i) :
    Outcome l i peers d code initial t (reference i) := by
  rw [reference,if_neg onFlag,if_neg live,← order]
  exact .running p h waits

theorem Emitting.done (h : Emitting l i d code initial m) (setup : Temporary l code m n)
    (publish : Publication l i code n t) :
    Outcome l i peers d code initial t (reference i) := by
  obtain ⟨_,closing,_⟩ := h.change
  rw [reference,if_neg closing.onFlag,if_pos closing.quiet]
  exact .done h setup publish

theorem completion_fits (i : Input) (room : 24+i.used+56 ≤ i.capacity) :
    ∃ r, completion i = some r ∧ r.reservation.usedAfter = i.used+56 := by
  have fit : EmitDone.length ≤ i.capacity - Action.bufferHeader - i.used := by
    unfold EmitDone.length Action.bufferHeader
    omega
  rw [completion,EmitDone.reference,Action.reference_fits fit]
  exact ⟨_,rfl,rfl⟩

theorem completion_short (i : Input) (short : i.capacity < 24+i.used+56) :
    completion i = none := by
  have low : i.capacity - Action.bufferHeader - i.used < EmitDone.length := by
    unfold EmitDone.length Action.bufferHeader
    omega
  rw [completion,EmitDone.reference,Action.reference_short low]
  rfl

end Discv5.LookupAdvance
