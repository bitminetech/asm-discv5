import ImportedProofs.Discv5OnPong.ARM64FindEntry
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

theorem find_frame {u : State} {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .node_find) (sitePC initial.pc 81))
    (entry : NodeFind.ARM64.Entry u)
    (run : NodeFind.ARM64.Completed u t ys) :
    Setup l code u.mem t.mem := by
  have frame := (ARM64.discv5_node_find.equal.memorySafety u t ys entry run).2.1
  intro q hit
  apply Crypto.ARM64.Imported.read8_of_cell
  apply frame q
  intro stack
  exact (call.find_stack o stack).separate o.envelope o.retire hit

theorem find_post {u : State} {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .node_find) (sitePC initial.pc 81))
    (arg : FindArgs l j u)
    (data : Searchable l i j u.mem)
    (entry : NodeFind.ARM64.Entry u)
    (run : NodeFind.ARM64.Completed u t ys) :
    Pinned l code initial (sitePC initial.pc 81) t ∧
      t.readReg64 (.gpr 0) = (foundAddress l i j) ∧
      Unchanged l s.mem t.mem := by
  have value := ARM64.discv5_node_find.equal.reference u t ys entry run
  have frame := find_frame o call entry run
  have done := call.resume (RequestEnd.ARM64.find_return entry run) (fun q hit => frame q (.inl hit))
  refine ⟨done,?_,
    fun q hit => (frame.same q hit).trans (call.setup.same q hit)⟩
  rw [NodeFind.ARM64.resultAddress,arg.result d data,arg.table data] at value
  unfold foundAddress
  cases hit : found i j <;> rw [hit] at value
  case none => exact value
  case some k =>
    change t.readReg64 (.gpr 0) = (NodeFind.ARM64.slotAddress (l.state+2096) k) at value
    rw [NodeFind.ARM64.slotAddress,Nat.mul_comm] at value
    exact value

end Discv5.OnPong.ARM64
