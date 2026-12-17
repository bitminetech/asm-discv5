import ImportedProofs.Discv5OnPong.ARM64Bounds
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

structure FindArgs (l : Layout) (j : Nat) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = l.scratch.base
  second : s.readReg64 (.gpr 1) = (record l j).base

variable {u : State}

theorem FindArgs.needle (h : FindArgs l j u) :
    NodeFind.ARM64.needle u = (record l j).base := by
  exact h.second

theorem FindArgs.context (h : FindArgs l j u) :
    NodeFind.ARM64.context u = l.scratch.base+8 := by
  exact congrArg (· + 8#64) h.first

theorem FindArgs.root (h : FindArgs l j u)
    (data : Searchable l i j u.mem) :
    u.mem.read64 (NodeFind.ARM64.context u) = l.state := by
  rw [h.context]
  exact data.ptr

theorem FindArgs.table (h : FindArgs l j u)
    (data : Searchable l i j u.mem) :
    NodeFind.ARM64.table u = l.state+2096 := by
  rw [NodeFind.ARM64.table,h.root data]
  rfl

theorem FindArgs.result (d : SendMessage.Input) (h : FindArgs l j u)
    (data : Searchable l i j u.mem) :
    NodeFind.reference (NodeFind.ARM64.slotData u) (NodeFind.ARM64.request u) = found i j := by
  have slot (n : Nat) : NodeFind.ARM64.slotAddress (NodeFind.ARM64.table u) n = member l n := by
    rw [NodeFind.ARM64.slotAddress,h.table data,Nat.mul_comm]
    rfl
  apply RequestEnd.find_node (i := ending l i d j)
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

end Discv5.OnPong.ARM64
