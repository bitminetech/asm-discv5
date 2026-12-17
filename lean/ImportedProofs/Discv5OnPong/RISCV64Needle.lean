import ImportedProofs.Discv5OnPong.RISCV64Bounds
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

structure FindArgs (l : Layout) (j : Nat) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some l.scratch.base
  second : s.regs.get? .x11 = some (record l j).base

variable {u : Machine}

theorem FindArgs.needle (h : FindArgs l j u) :
    NodeFind.RISCV64.needle u = (record l j).base := by
  rw [NodeFind.RISCV64.needle,h.second]; rfl

theorem FindArgs.context (h : FindArgs l j u) :
    NodeFind.RISCV64.context u = l.scratch.base+8 := by
  rw [NodeFind.RISCV64.context,NodeFind.RISCV64.scratch,h.first]; rfl

theorem FindArgs.root (h : FindArgs l j u)
    (data : Searchable l i j (ramView p u)) :
    NodeFind.RISCV64.statePointer p u = l.state := by
  rw [NodeFind.RISCV64.statePointer,← view_word,h.context]
  exact data.ptr

theorem FindArgs.table (h : FindArgs l j u)
    (data : Searchable l i j (ramView p u)) :
    NodeFind.RISCV64.table p u = l.state+2096 := by
  rw [NodeFind.RISCV64.table,h.root data]
  rfl

theorem FindArgs.result (d : SendMessage.Input) (h : FindArgs l j u)
    (data : Searchable l i j (ramView p u)) :
    NodeFind.reference (NodeFind.RISCV64.slotData p u) (NodeFind.RISCV64.request p u) = found i j := by
  have slot (n : Nat) : NodeFind.RISCV64.slotAddress (NodeFind.RISCV64.table p u) n = member l n := by
    rw [NodeFind.RISCV64.slotAddress,h.table data,Nat.mul_comm]
    rfl
  apply RequestEnd.find_node (i := ending l i d j)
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

end Discv5.OnPong.RISCV64
