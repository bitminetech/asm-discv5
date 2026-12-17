import ImportedProofs.Discv5RequestEnd.X86_64Resume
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

theorem find_frame {u : Cpu} {authn : NodeFind.X86_64.Authority} {ys} (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.rip .node_find) (sitePC initial.rip 17))
    (entry : NodeFind.X86_64.Entry authn u)
    (run : NodeFind.X86_64.Completed u t ys) :
    LookupStart.Setup l code (byteView u.mem) (byteView t.mem) := by
  have frame := (X86_64.discv5_node_find.equal.memorySafety authn u t ys entry run).2
  intro q hit
  apply frame q
  intro stack
  exact (call.find_stack o stack).1.separate o.envelope o.space hit

theorem find_post {u : Cpu} {authn : NodeFind.X86_64.Authority} {ys} {r : Fin 32} (o : Start l i book d code initial)
    (parent : Pinned l code initial (sitePC initial.rip 14) s)
    (call : Handoff l code s u (childPC initial.rip .node_find) (sitePC initial.rip 17))
    (arg : FindArgs l initial u)
    (data : Released l i book d code r (byteView s.mem))
    (purpose : i.purpose = 2)
    (entry : NodeFind.X86_64.Entry authn u)
    (run : NodeFind.X86_64.Completed u t ys) :
    Pinned l code initial (sitePC initial.rip 17) t ∧
      t.regs.rax = (nodeResult i) ∧
      Released l i book d code r (byteView t.mem) ∧
      LookupAdvance.Unchanged l (byteView s.mem) (byteView t.mem) := by
  have before := data.keep call.setup.same
  have value := X86_64.discv5_node_find.equal.reference authn u t ys entry run
  have frame := find_frame o call entry run
  have done := call.resume (find_return entry run) (fun q hit => frame q (.inl hit))
  refine ⟨done.pins parent,?_,before.keep frame.same,
    fun q hit => (frame.same q hit).trans (call.setup.same q hit)⟩
  rw [NodeFind.X86_64.resultAddress,arg.result o before purpose,arg.table before] at value
  unfold nodeResult
  cases hit : peer i <;> rw [hit] at value
  case none => exact value
  case some j =>
    change t.regs.rax = (NodeFind.X86_64.slotAddress i.nodes j) at value
    rw [NodeFind.X86_64.slotAddress,Nat.mul_comm] at value
    exact value

theorem search_frame {u : Cpu} {authn : CandidateFind.X86_64.Authority} {ys} (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.rip .candidate_find) (sitePC initial.rip 50))
    (entry : CandidateFind.X86_64.Entry authn u)
    (run : CandidateFind.X86_64.Completed u t ys) :
    LookupStart.Setup l code (byteView u.mem) (byteView t.mem) := by
  have frame := (X86_64.discv5_candidate_find.equal.memorySafety authn u t ys entry run).2
  intro q hit
  apply frame q
  intro stack
  exact (call.search_stack o stack).1.separate o.envelope o.space hit

theorem search_post {u : Cpu} {authn : CandidateFind.X86_64.Authority} {ys} {r : Fin 32} (o : Start l i book d code initial)
    (parent : Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.rip 47) s)
    (call : Handoff l code s u (childPC initial.rip .candidate_find) (sitePC initial.rip 50))
    (arg : SearchArgs l i.lookup.lookup initial u)
    (data : Released l i book d code r (byteView s.mem))
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (entry : CandidateFind.X86_64.Entry authn u)
    (run : CandidateFind.X86_64.Completed u t ys) :
    Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.rip 50) t ∧
      t.regs.rax = (searchResult i) ∧
      Released l i book d code r (byteView t.mem) ∧
      LookupAdvance.Unchanged l (byteView s.mem) (byteView t.mem) := by
  have before := data.keep call.setup.same
  have value := X86_64.discv5_candidate_find.equal.reference authn u t ys entry run
  have frame := search_frame o call entry run
  have done := call.resume (search_return entry run) (fun q hit => frame q (.inl hit))
  refine ⟨done.located parent,?_,before.keep frame.same,
    fun q hit => (frame.same q hit).trans (call.setup.same q hit)⟩
  unfold CandidateFind.X86_64.Returned at value
  rw [arg.result o before purpose active] at value
  exact value

end Discv5.RequestEnd.X86_64
