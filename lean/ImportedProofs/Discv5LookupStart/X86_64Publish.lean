import ImportedProofs.Discv5LookupStart.X86_64DoneEntry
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

open LookupAdvance (targetByte)

variable {u : Cpu} {auth : EmitDone.X86_64.Grants}

theorem published_bytes {ticket : Action.Reservation}
    (facts : QueueData l i initial u) (ready : ReadyDone l i d code (source initial) (byteView u.mem))
    (record : EmitDone.X86_64.Published u ⟨ticket,EmitDone.X86_64.targetBytes u,0⟩ t) :
    Published l i ⟨ticket,targetByte i.target,0⟩ (byteView t.mem) := by
  obtain ⟨_,out,used⟩ := facts.areas ready
  unfold EmitDone.X86_64.Published at record
  rw [out,used] at record
  obtain ⟨count,header,peer,found⟩ := record
  rw [byteView_read64] at count found
  exact ⟨count,header,fun k hk => (peer k hk).trans (facts.contents k hk),found⟩

theorem publication (o : Start l i book d code initial) (call : Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 21))
    (facts : QueueData l i initial u) (ready : ReadyDone l i d code (source initial) (byteView u.mem))
    (answer : EmitDone.X86_64.Result u t) :
    Publication l i code (byteView u.mem) (byteView t.mem) := by
  unfold EmitDone.X86_64.Result at answer
  rw [facts.capacity,facts.count,facts.ticket] at answer
  unfold Publication completion
  unfold EmitDone.reference at answer ⊢
  cases h : Action.reference i.capacity i.used EmitDone.length EmitDone.kind with
  | none =>
    rw [h] at answer
    intro q _ miss
    exact answer q (fun hit => miss (call.nested o hit))
  | some ticket =>
    rw [h] at answer
    refine ⟨published_bytes facts ready answer.1,?_⟩
    intro q _ miss free count
    obtain ⟨_,out,used⟩ := facts.areas ready
    apply answer.2 q (fun hit => miss (call.nested o hit))
    · rw [out]; exact free
    · rw [used]; exact count

end Discv5.LookupStart.X86_64
