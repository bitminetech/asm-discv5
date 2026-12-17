import ImportedProofs.Discv5RequestEnd.ARM64Resume
namespace Discv5.RequestEnd.ARM64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem find_frame {u : State} {ys} (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.pc .node_find) (sitePC initial.pc 17))
    (entry : NodeFind.ARM64.Entry u)
    (run : NodeFind.ARM64.Completed u t ys) :
    LookupStart.Setup l code u.mem t.mem := by
  have frame := (ARM64.discv5_node_find.equal.memorySafety u t ys entry run).2.1
  intro q hit
  apply Crypto.ARM64.Imported.read8_of_cell
  apply frame q
  intro stack
  exact (call.find_stack o stack).separate o.envelope o.space hit

theorem find_post {u : State} {ys} {r : Fin 32} (o : Start l i book d code initial)
    (parent : Pinned l code initial (sitePC initial.pc 14) s)
    (call : Handoff l code s u (childPC initial.pc .node_find) (sitePC initial.pc 17))
    (arg : FindArgs l initial u)
    (data : Released l i book d code r s.mem)
    (purpose : i.purpose = 2)
    (entry : NodeFind.ARM64.Entry u)
    (run : NodeFind.ARM64.Completed u t ys) :
    Pinned l code initial (sitePC initial.pc 17) t ∧
      t.readReg64 (.gpr 0) = (nodeResult i) ∧
      Released l i book d code r t.mem ∧
      LookupAdvance.Unchanged l s.mem t.mem := by
  have before := data.keep call.setup.same
  have value := ARM64.discv5_node_find.equal.reference u t ys entry run
  have frame := find_frame o call entry run
  have done := call.resume (find_return entry run) (fun q hit => frame q (.inl hit))
  refine ⟨done.pins parent,?_,before.keep frame.same,
    fun q hit => (frame.same q hit).trans (call.setup.same q hit)⟩
  rw [NodeFind.ARM64.resultAddress,arg.result o before purpose,arg.table before] at value
  unfold nodeResult
  cases hit : peer i <;> rw [hit] at value
  case none => exact value
  case some j =>
    change t.readReg64 (.gpr 0) = (NodeFind.ARM64.slotAddress i.nodes j) at value
    rw [NodeFind.ARM64.slotAddress,Nat.mul_comm] at value
    exact value

theorem search_frame {u : State} {ys} (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.pc .candidate_find) (sitePC initial.pc 55))
    (entry : CandidateFind.ARM64.Entry u)
    (run : CandidateFind.ARM64.Completed u t ys) :
    LookupStart.Setup l code u.mem t.mem := by
  have frame := (ARM64.discv5_candidate_find.equal.memorySafety u t ys entry run).2.1
  intro q hit
  apply Crypto.ARM64.Imported.read8_of_cell
  apply frame q
  intro stack
  exact (call.search_stack o stack).separate o.envelope o.space hit

theorem search_post {u : State} {ys} {r : Fin 32} (o : Start l i book d code initial)
    (parent : Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.pc 52) s)
    (call : Handoff l code s u (childPC initial.pc .candidate_find) (sitePC initial.pc 55))
    (arg : SearchArgs l i.lookup.lookup initial u)
    (data : Released l i book d code r s.mem)
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (entry : CandidateFind.ARM64.Entry u)
    (run : CandidateFind.ARM64.Completed u t ys) :
    Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.pc 55) t ∧
      t.readReg64 (.gpr 0) = (searchResult i) ∧
      Released l i book d code r t.mem ∧
      LookupAdvance.Unchanged l s.mem t.mem := by
  have before := data.keep call.setup.same
  have value := ARM64.discv5_candidate_find.equal.reference u t ys entry run
  have frame := search_frame o call entry run
  have done := call.resume (search_return entry run) (fun q hit => frame q (.inl hit))
  refine ⟨done.located parent,?_,before.keep frame.same,
    fun q hit => (frame.same q hit).trans (call.setup.same q hit)⟩
  unfold CandidateFind.ARM64.Returned at value
  rw [arg.result o before purpose active] at value
  exact value

end Discv5.RequestEnd.ARM64
