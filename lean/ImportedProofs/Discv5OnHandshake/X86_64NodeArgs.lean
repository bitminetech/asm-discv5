import ImportedProofs.Discv5OnHandshake.Nodes
import ImportedProofs.Discv5OnHandshake.X86_64Back
import ImportedProofs.Discv5RequestEnd.X86_64Host
import ImportedProofs.Discv5PacketEncode.X86_64Platform
import Equal.Discv5NodeFindX86_64

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout)
open OnMessagePacket (callSP local_slice retained_outside retained_frame Retained Intact)
open PacketEncode (SameBytes)
open PacketEncode.X86_64 (fixedRegs)
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {s t : Cpu} {auth : NodeFind.X86_64.Authority}

structure NodeArgs (l : Layout) (s : Cpu) : Prop where
  first : s.regs.rdi = l.scratch.base
  second : s.regs.rsi = (l.scratch.base + 176)

variable {u : Cpu}

theorem NodeArgs.needle (h : NodeArgs l u) :
    NodeFind.X86_64.needle u = (l.scratch.base + 176) := by
  exact h.second

theorem NodeArgs.context (h : NodeArgs l u) :
    NodeFind.X86_64.context u = l.scratch.base+8 := by
  exact congrArg (· + 8#64) h.first

theorem NodeArgs.root (h : NodeArgs l u)
    (data : Searchable l i (byteView u.mem)) :
    u.mem.readSize .q (NodeFind.X86_64.context u) = l.state := by
  rw [byteView_read64,h.context]
  exact data.ptr

theorem NodeArgs.table (h : NodeArgs l u)
    (data : Searchable l i (byteView u.mem)) :
    NodeFind.X86_64.table u = l.state+2096 := by
  rw [NodeFind.X86_64.table,h.root data]
  rfl

theorem NodeArgs.result (h : NodeArgs l u)
    (data : Searchable l i (byteView u.mem)) :
    NodeFind.reference (NodeFind.X86_64.slotData u) (NodeFind.X86_64.request u) = lookup i := by
  have slot (n : Nat) : NodeFind.X86_64.slotAddress (NodeFind.X86_64.table u) n = member l n := by
    rw [NodeFind.X86_64.slotAddress,h.table data,Nat.mul_comm]
    rfl
  apply search_congr
  · intro b small
    rw [NodeFind.X86_64.request,h.needle]
    exact data.needle b small
  · intro n small
    unfold NodeFind.X86_64.slotData
    rw [slot]
    exact (data.peers n small).1
  · intro n small b bound
    change (byteView u.mem).read8 (NodeFind.X86_64.slotAddress (NodeFind.X86_64.table u) n + 0#64 + BitVec.ofNat 64 b) = _
    rw [slot,BitVec.add_zero]
    exact (data.peers n small).2 b bound

theorem node_args (call : AtChild base l q .node s) (work : q.work = l.scratch.base) :
    NodeArgs l s := by
  have a := call.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true,work] at a
  exact ⟨a.1,a.2⟩

theorem NodeArgs.address (h : NodeArgs l u) (data : Searchable l i (byteView u.mem)) :
    NodeFind.X86_64.resultAddress u = located l i := by
  have slot (n : Nat) : NodeFind.X86_64.slotAddress (NodeFind.X86_64.table u) n = member l n := by
    rw [NodeFind.X86_64.slotAddress,h.table data,Nat.mul_comm]
    rfl
  rw [NodeFind.X86_64.resultAddress,h.result data,funext slot]
  rfl

end Discv5.OnHandshake.X86_64
