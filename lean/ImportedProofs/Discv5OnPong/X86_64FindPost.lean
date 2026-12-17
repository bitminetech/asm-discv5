import ImportedProofs.Discv5OnPong.X86_64FindEntry
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

theorem find_frame {u : Cpu} {authn : NodeFind.X86_64.Authority} {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .node_find) (sitePC initial.rip 83))
    (entry : NodeFind.X86_64.Entry authn u)
    (run : NodeFind.X86_64.Completed u t ys) :
    Setup l code (byteView u.mem) (byteView t.mem) := by
  have frame := (X86_64.discv5_node_find.equal.memorySafety authn u t ys entry run).2
  intro q hit
  apply frame q
  intro stack
  exact (call.find_stack o stack).1.separate o.envelope o.retire hit

theorem find_post {u : Cpu} {authn : NodeFind.X86_64.Authority} {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .node_find) (sitePC initial.rip 83))
    (arg : FindArgs l j u)
    (data : Searchable l i j (byteView u.mem))
    (entry : NodeFind.X86_64.Entry authn u)
    (run : NodeFind.X86_64.Completed u t ys) :
    Pinned l code initial (sitePC initial.rip 83) t ∧
      t.regs.rax = (foundAddress l i j) ∧
      Unchanged l (byteView s.mem) (byteView t.mem) := by
  have value := X86_64.discv5_node_find.equal.reference authn u t ys entry run
  have frame := find_frame o call entry run
  have done := call.resume (RequestEnd.X86_64.find_return entry run) (fun q hit => frame q (.inl hit))
  refine ⟨done,?_,
    fun q hit => (frame.same q hit).trans (call.setup.same q hit)⟩
  rw [NodeFind.X86_64.resultAddress,arg.result d data,arg.table data] at value
  unfold foundAddress
  cases hit : found i j <;> rw [hit] at value
  case none => exact value
  case some k =>
    change t.regs.rax = (NodeFind.X86_64.slotAddress (l.state+2096) k) at value
    rw [NodeFind.X86_64.slotAddress,Nat.mul_comm] at value
    exact value

end Discv5.OnPong.X86_64
