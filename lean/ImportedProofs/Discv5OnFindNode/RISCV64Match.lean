import ImportedProofs.Discv5OnFindNode.RISCV64Comparable
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

theorem field_public (_same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 17))
    (h' : Handoff p base l code other s' u' (childPC base .msg_field) (sitePC base 17))
    (a : FieldArgs p l i.query u) (b : FieldArgs p l i.query u') :
    Discv5.Requirements.MsgField.RISCV64.PublicEq (view p u) (view p u') u u' (shape i.query) (shape i.query) :=
  ⟨Option.some.inj (a.pcReg.symm.trans ((h.pc.trans h'.pc.symm).trans b.pcReg)),
    a.header.trans b.header.symm,a.table.trans b.table.symm,a.index.trans b.index.symm,
    h.back.trans h'.back.symm,rfl⟩

theorem distance_public (_same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .log_distance) (sitePC base 99))
    (h' : Handoff p base l code other s' u' (childPC base .log_distance) (sitePC base 99))
    (a : LogArgs p l i j u) (b : LogArgs p l i j u') :
    LogDistance.RISCV64.SamePublic (view p u) (view p u') u u' := by
  refine ⟨⟨a.left.trans b.left.symm,a.right.trans b.right.symm,h.back.trans h'.back.symm,h.sp.trans h'.sp.symm⟩,?_⟩
  intro k hk
  rw [a.left,a.right,b.left,b.right]
  exact ⟨(a.nodes.localId k hk).trans (b.nodes.localId k hk).symm,
    (a.nodes.peerId j a.fit a.activeSlot k hk).trans
      (b.nodes.peerId j b.fit b.activeSlot k hk).symm⟩

theorem current_offset (o : Start p base l i d code initial) (child : OnFindNode.Child i.query j z)
    (stable : Preserved l (ramView p initial) (ramView p u)) :
    OnFindNode.start (ramView p u) (location l i.query j) =
      OnFindNode.start (ramView p initial) (location l i.query j) := by
  have v := o.before.valid
  have table : SameBytes (ramView p initial) (ramView p u) (itemsArea l) :=
    stable.work v (by have := v.room; omega) (by decide) (.inr (by decide))
  have data := table.inside (o.before.decoded.inside v)
  have fit := child_bounds child
  have cell := data.inside (descriptor_in j (Nat.lt_of_lt_of_le fit.1 fit.2.2) data.valid)
  exact cell.word 8 (by simp)

end Discv5.OnFindNode.RISCV64
