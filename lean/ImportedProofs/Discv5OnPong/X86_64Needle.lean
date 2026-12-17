import ImportedProofs.Discv5OnPong.X86_64Bounds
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

structure FindArgs (l : Layout) (j : Nat) (s : Cpu) : Prop where
  first : s.regs.rdi = l.scratch.base
  second : s.regs.rsi = (record l j).base

variable {u : Cpu}

theorem FindArgs.needle (h : FindArgs l j u) :
    NodeFind.X86_64.needle u = (record l j).base := by
  exact h.second

theorem FindArgs.context (h : FindArgs l j u) :
    NodeFind.X86_64.context u = l.scratch.base+8 := by
  exact congrArg (· + 8#64) h.first

theorem FindArgs.root (h : FindArgs l j u)
    (data : Searchable l i j (byteView u.mem)) :
    u.mem.readSize .q (NodeFind.X86_64.context u) = l.state := by
  rw [byteView_read64,h.context]
  exact data.ptr

theorem FindArgs.table (h : FindArgs l j u)
    (data : Searchable l i j (byteView u.mem)) :
    NodeFind.X86_64.table u = l.state+2096 := by
  rw [NodeFind.X86_64.table,h.root data]
  rfl

theorem FindArgs.result (d : SendMessage.Input) (h : FindArgs l j u)
    (data : Searchable l i j (byteView u.mem)) :
    NodeFind.reference (NodeFind.X86_64.slotData u) (NodeFind.X86_64.request u) = found i j := by
  have slot (n : Nat) : NodeFind.X86_64.slotAddress (NodeFind.X86_64.table u) n = member l n := by
    rw [NodeFind.X86_64.slotAddress,h.table data,Nat.mul_comm]
    rfl
  apply RequestEnd.find_node (i := ending l i d j)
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

end Discv5.OnPong.X86_64
