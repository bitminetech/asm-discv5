import ImportedProofs.Discv5OnFindNode.RISCV64Match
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

theorem item_public (same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .item_uint) (sitePC base 40))
    (h' : Handoff p base l code other s' u' (childPC base .item_uint) (sitePC base 40))
    (a : ItemArgs p l (location l i.query j) z u) (b : ItemArgs p l (location l i.query j) z u')
    (o : Start p base l i d code initial) (o' : Start p base l i d' code other)
    (child : OnFindNode.Child i.query j z)
    (stable : Preserved l (ramView p initial) (ramView p u))
    (stable' : Preserved l (ramView p other) (ramView p u')) :
    ItemUInt.RISCV64.SamePublic (ReqidOut.RISCV64.layout p) u u' := by
  have kind := a.incoming.kind.trans b.incoming.kind.symm
  have size (k : (ramView p u).read64 (location l i.query j) = 1#64) :=
    (a.incoming.size k).trans (b.incoming.size (kind.symm.trans k)).symm
  refine ⟨a.work.trans b.work.symm,a.field.trans b.field.symm,h.back.trans h'.back.symm,h.sp.trans h'.sp.symm,?_,?_,?_⟩
  · intro _
    rw [a.kind,b.kind,kind]
  · intro _ k
    rw [a.kind] at k
    rw [a.size,b.size,size k]
  · intro parsed
    rw [ItemUInt.RISCV64.parsedBytes,a.kind,a.size] at parsed
    obtain ⟨_,k,limit⟩ := parsed
    have k' := kind.symm.trans k
    have sizeEq := size k
    constructor
    · rw [a.offset,b.offset,current_offset o child stable,current_offset o' child stable']
      apply same.offsets j z child
      · exact a.incoming.kind.symm.trans k
      · rw [← a.incoming.size k]
        exact limit
    rw [a.payload,b.payload]
    by_cases pos : 0 < (width (ramView p u) (location l i.query j)).toNat
    · exact (a.incoming.bytes ⟨k,limit,pos⟩).trans
        (b.incoming.bytes ⟨k',by rwa [← sizeEq],by rwa [← sizeEq]⟩).symm
    · have zero := Nat.eq_zero_of_not_pos pos
      rw [payload,payload,← sizeEq,zero]
      rfl

end Discv5.OnFindNode.RISCV64
