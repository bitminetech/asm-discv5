import ImportedProofs.Discv5OnNodes.AnswerKeys
import ImportedProofs.Discv5OnNodes.X86_64ScanTrace
import ImportedProofs.Discv5RequestEnd.Choice
import ImportedProofs.Discv5RequestEnd.X86_64Contract
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}


open Discv5.NodeAdd.X86_64 (spillAddress)

variable {b : Input}

structure AnswerPublic (c : Driver l i book d code initial)
    (c' : Driver l b book' d' code other) : Prop where
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp
  keys : AnswerKeys i b
  capacity : i.lookup.capacity = b.lookup.capacity
  used : i.lookup.used = b.lookup.used
  choices : i.purpose = 1 → i.lookup.active ≠ 0 → ∀ k : Option Nat, candidate i = k →
    ∀ pos trial prior, (.request pos trial prior) ∈ LookupAdvance.route (nextLookup i k) →
    ∀ trial' prior', (.request pos trial' prior') ∈ LookupAdvance.route (nextLookup b k) →
    trial.kind = trial'.kind → trial.count = trial'.count →
    trial.distances = trial'.distances → trial.allocated = trial'.allocated →
    ∀ j, trial.allocated = some j →
      (LookupAdvance.feed l (nextLookup i k) book (byteView initial.mem) d prior).sequence =
        (LookupAdvance.feed l (nextLookup b k) book' (byteView other.mem) d' prior').sequence ∧
      SendMessage.PublicChoice (LookupAdvance.planned l (nextLookup i k) book (byteView initial.mem) d pos trial prior)
        (LookupAdvance.planned l (nextLookup b k) book' (byteView other.mem) d' pos trial' prior') ∧
      ∀ v v' u u', (((c.advance k v).request pos trial prior u) j).bind =
        (((c'.advance k v').request pos trial' prior' u') j).bind

variable {book' : LookupAdvance.Peers} {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l b book' d' code other}

theorem answer_local (same : AnswerPublic c c') :
    (startTrace initial i) = (startTrace other b) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  have localOp : observe (afterPush initial 6) (instructionAt 6) =
      observe (afterPush other 6) (instructionAt 6) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [same.start]
  rw [startTrace,startTrace,localOp]
  simp only [prologueTrace,prologueEvent,spillAddress,finishTrace,popTrace,popEvent,
    ptr,same.start,same.keys.request,and_self]


theorem answer_launch {a : Option Nat} (same : AnswerPublic c c')
    (o : Start l i book d code initial) (o' : Start l b book' d' code other)
    (pick : candidate i = a) (pick' : candidate b = a)
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (h : Handoff l code s u (childPC initial.rip .lookup_advance) (sitePC initial.rip 60)) (h' : Handoff l code s' u' (childPC other.rip .lookup_advance) (sitePC other.rip 60))
    (change : Writes l (byteView initial.mem) (byteView u.mem) (cleared i :: replies i a))
    (change' : Writes l (byteView other.mem) (byteView u'.mem) (cleared b :: replies b a))
    (valid : (nextLookup i a).Valid) (valid' : (nextLookup b a).Valid) :
    LookupAdvance.X86_64.ScanPublic (c.advance a u) (c'.advance a u') := by
  refine ⟨(h.pc.trans ((congrArg (fun z => (childPC z .lookup_advance)) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,same.keys.next purpose active a,?_,?_,?_⟩
  · cases a <;> exact same.capacity
  · cases a <;> exact same.used
  intro pos trial prior mem trial' prior' mem' kind count dist alloc j chosen
  obtain ⟨seq,choice,bind⟩ := same.choices purpose active a pick pos trial prior mem trial' prior' mem' kind count dist alloc j chosen
  obtain ⟨_,before⟩ := o.before
  obtain ⟨_,before'⟩ := o'.before
  simp only [LookupAdvance.planned,LookupAdvance.recipient,LookupAdvance.feed,
    change.counters o.space.valid before.layout pick valid,
    change'.counters o'.space.valid before'.layout pick' valid']
  exact ⟨seq,choice,bind u u'⟩

end Discv5.RequestEnd.X86_64
