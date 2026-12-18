import ImportedProofs.Discv5OnHandshake.Nodes
import ImportedProofs.Discv5OnHandshake.RISCV64Back
import ImportedProofs.Discv5RequestEnd.RISCV64Host
import ImportedProofs.Discv5PacketEncode.RISCV64Platform
import Equal.Discv5NodeFindRISCV64

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout)
open OnMessagePacket (callSP local_slice retained_outside retained_frame Retained Intact)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (fixedRegs ramView view_word)
open LogDistance.RISCV64 (Machine link)
open Bucket.RISCV64 (Placement view savedGpr)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {s t : Machine} {p : Placement}

structure NodeArgs (l : Layout) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some l.scratch.base
  second : s.regs.get? .x11 = some (l.scratch.base + 176)

variable {u : Machine}

theorem NodeArgs.needle (h : NodeArgs l u) :
    NodeFind.RISCV64.needle u = (l.scratch.base + 176) := by
  rw [NodeFind.RISCV64.needle,h.second]; rfl

theorem NodeArgs.context (h : NodeArgs l u) :
    NodeFind.RISCV64.context u = l.scratch.base+8 := by
  rw [NodeFind.RISCV64.context,NodeFind.RISCV64.scratch,h.first]; rfl

theorem NodeArgs.root (h : NodeArgs l u)
    (data : Searchable l i (ramView p u)) :
    NodeFind.RISCV64.statePointer p u = l.state := by
  rw [NodeFind.RISCV64.statePointer,← view_word,h.context]
  exact data.ptr

theorem NodeArgs.table (h : NodeArgs l u)
    (data : Searchable l i (ramView p u)) :
    NodeFind.RISCV64.table p u = l.state+2096 := by
  rw [NodeFind.RISCV64.table,h.root data]
  rfl

theorem NodeArgs.result (h : NodeArgs l u)
    (data : Searchable l i (ramView p u)) :
    NodeFind.reference (NodeFind.RISCV64.slotData p u) (NodeFind.RISCV64.request p u) = lookup i := by
  have slot (n : Nat) : NodeFind.RISCV64.slotAddress (NodeFind.RISCV64.table p u) n = member l n := by
    rw [NodeFind.RISCV64.slotAddress,h.table data,Nat.mul_comm]
    rfl
  apply search_congr
  · intro b small
    rw [NodeFind.RISCV64.request,h.needle]
    exact data.needle b small
  · intro n small
    unfold NodeFind.RISCV64.slotData
    rw [slot]
    exact (data.peers n small).1
  · intro n small b bound
    change (ramView p u).read8 (NodeFind.RISCV64.slotAddress (NodeFind.RISCV64.table p u) n + 0#64 + BitVec.ofNat 64 b) = _
    rw [slot,BitVec.add_zero]
    exact (data.peers n small).2 b bound

theorem node_args (call : AtChild base l q .node s) (work : q.work = l.scratch.base) :
    NodeArgs l s := by
  have a := call.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    and_true,work] at a
  exact ⟨a.1,a.2⟩

theorem NodeArgs.address (h : NodeArgs l u) (data : Searchable l i (ramView p u)) :
    NodeFind.RISCV64.resultAddress p u = located l i := by
  have slot (n : Nat) : NodeFind.RISCV64.slotAddress (NodeFind.RISCV64.table p u) n = member l n := by
    rw [NodeFind.RISCV64.slotAddress,h.table data,Nat.mul_comm]
    rfl
  rw [NodeFind.RISCV64.resultAddress,h.result data,funext slot]
  rfl

end Discv5.OnHandshake.RISCV64
