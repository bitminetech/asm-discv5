import ImportedProofs.Discv5OnHandshake.Nodes
import ImportedProofs.Discv5OnHandshake.ARM64Back
import ImportedProofs.Discv5RequestEnd.ARM64Host
import ImportedProofs.Discv5PacketEncode.ARM64Platform
import Equal.Discv5NodeFindARM64

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout)
open OnMessagePacket (callSP local_slice retained_outside retained_frame Retained Intact)
open PacketEncode (SameBytes)
open PacketEncode.ARM64 (fixedRegs)
open Arm64

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {s t : State}

structure NodeArgs (l : Layout) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = l.scratch.base
  second : s.readReg64 (.gpr 1) = (l.scratch.base + 176)

variable {u : State}

theorem NodeArgs.needle (h : NodeArgs l u) :
    NodeFind.ARM64.needle u = (l.scratch.base + 176) := by
  exact h.second

theorem NodeArgs.context (h : NodeArgs l u) :
    NodeFind.ARM64.context u = l.scratch.base+8 := by
  exact congrArg (· + 8#64) h.first

theorem NodeArgs.root (h : NodeArgs l u)
    (data : Searchable l i u.mem) :
    u.mem.read64 (NodeFind.ARM64.context u) = l.state := by
  rw [h.context]
  exact data.ptr

theorem NodeArgs.table (h : NodeArgs l u)
    (data : Searchable l i u.mem) :
    NodeFind.ARM64.table u = l.state+2096 := by
  rw [NodeFind.ARM64.table,h.root data]
  rfl

theorem NodeArgs.result (h : NodeArgs l u)
    (data : Searchable l i u.mem) :
    NodeFind.reference (NodeFind.ARM64.slotData u) (NodeFind.ARM64.request u) = lookup i := by
  have slot (n : Nat) : NodeFind.ARM64.slotAddress (NodeFind.ARM64.table u) n = member l n := by
    rw [NodeFind.ARM64.slotAddress,h.table data,Nat.mul_comm]
    rfl
  apply search_congr
  · intro b small
    rw [NodeFind.ARM64.request,h.needle]
    exact data.needle b small
  · intro n small
    unfold NodeFind.ARM64.slotData
    rw [slot]
    exact (data.peers n small).1
  · intro n small b bound
    change u.mem.read8 (NodeFind.ARM64.slotAddress (NodeFind.ARM64.table u) n + 0#64 + BitVec.ofNat 64 b) = _
    rw [slot,BitVec.add_zero]
    exact (data.peers n small).2 b bound

theorem node_args (call : AtChild base l q .node s) (work : q.work = l.scratch.base) :
    NodeArgs l s := by
  have a := call.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true,work] at a
  exact ⟨a.1,a.2⟩

theorem NodeArgs.address (h : NodeArgs l u) (data : Searchable l i u.mem) :
    NodeFind.ARM64.resultAddress u = located l i := by
  have slot (n : Nat) : NodeFind.ARM64.slotAddress (NodeFind.ARM64.table u) n = member l n := by
    rw [NodeFind.ARM64.slotAddress,h.table data,Nat.mul_comm]
    rfl
  rw [NodeFind.ARM64.resultAddress,h.result data,funext slot]
  rfl

end Discv5.OnHandshake.ARM64
