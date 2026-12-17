import ImportedProofs.Discv5LookupStart.Choice
import ImportedProofs.Discv5LookupStart.X86_64Contract
namespace Discv5.LookupStart.X86_64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

open Discv5.NodeAdd.X86_64 (spillAddress)

structure Comparable (c : Driver l i book d code initial)
    (c' : Driver l i book' d' code other) : Prop where
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp
  target : source initial = source other
  choices : ∀ k : Fin 4, vacant i = some k →
    ∀ pos trial prior, (.request pos trial prior) ∈ LookupAdvance.route (lookup i k) →
    ∀ j, trial.allocated = some j →
      (LookupAdvance.feed l (lookup i k) (recipients i book d) (byteView initial.mem) d prior).sequence =
        (LookupAdvance.feed l (lookup i k) (recipients i book' d') (byteView other.mem) d' prior).sequence ∧
      SendMessage.PublicChoice (LookupAdvance.planned l (lookup i k) (recipients i book d) (byteView initial.mem) d pos trial prior)
        (LookupAdvance.planned l (lookup i k) (recipients i book' d') (byteView other.mem) d' pos trial prior) ∧
      ∀ v v' u u', (((c.advance k v).request pos trial prior u) j).bind =
        (((c'.advance k v').request pos trial prior u') j).bind

variable {book' : Directory} {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i book' d' code other}

theorem local_trace (same : Comparable c c') :
    (startTrace initial l) = (startTrace other l) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  have localOp : observe (afterPush initial 6) (instructionAt 6) =
      observe (afterPush other 6) (instructionAt 6) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [same.start]
  rw [startTrace,startTrace,localOp]
  simp only [prologueTrace,prologueEvent,spillAddress,finishTrace,popTrace,popEvent,
    ptr,same.start,and_self]


theorem launch_public (same : Comparable c c')
    (o : Start l i book d code initial) (o' : Start l i book' d' code other)
    (pick : vacant i = some k)
    (h : Handoff l code s u (childPC initial.rip .lookup_advance) (sitePC initial.rip 45)) (h' : Handoff l code s' u' (childPC other.rip .lookup_advance) (sitePC other.rip 45))
    (change : Mutation l (lookupArea l k) (byteView initial.mem) (byteView u.mem))
    (change' : Mutation l (lookupArea l k) (byteView other.mem) (byteView u'.mem)) :
    LookupAdvance.X86_64.Comparable (c.advance k u) (c'.advance k u') := by
  refine ⟨(h.pc.trans ((congrArg (fun z => (childPC z .lookup_advance)) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,?_⟩
  intro pos trial prior mem j chosen
  obtain ⟨seq,choice,bind⟩ := same.choices k pick pos trial prior mem j chosen
  simp only [LookupAdvance.planned,LookupAdvance.recipient,LookupAdvance.feed,
    change.counters o.space,change'.counters o'.space]
  exact ⟨seq,choice,bind u u'⟩
end Discv5.LookupStart.X86_64
