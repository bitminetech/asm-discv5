import ImportedProofs.Discv5OnFindNode.ARM64Match
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i d' code other}

theorem item_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .item_uint) (sitePC initial.pc 32))
    (h' : Handoff l code other s' u' (childPC other.pc .item_uint) (sitePC other.pc 32))
    (a : ItemArgs l (location l i.query j) z u) (b : ItemArgs l (location l i.query j) z u')
    (o : Start l i d code initial) (o' : Start l i d' code other)
    (child : OnFindNode.Child i.query j z)
    (stable : Preserved l initial.mem u.mem)
    (stable' : Preserved l other.mem u'.mem) :
    ItemUInt.ARM64.SamePublic u u' := by
  have kind := a.incoming.kind.trans b.incoming.kind.symm
  have size (k : u.mem.read64 (location l i.query j) = 1#64) :=
    (a.incoming.size k).trans (b.incoming.size (kind.symm.trans k)).symm
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .item_uint) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
    h.back.trans ((congrArg (fun p => sitePC p 32) same.start).trans h'.back.symm),
    a.work.trans b.work.symm,a.field.trans b.field.symm,?_,?_,?_⟩
  · intro _
    rw [a.kind,b.kind,kind]
  · intro _ k
    rw [a.kind] at k
    rw [a.size,b.size,size k]
  · intro parsed
    rw [ItemUInt.ARM64.parsedBytes,a.kind,a.size] at parsed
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
    by_cases pos : 0 < (width u.mem (location l i.query j)).toNat
    · exact (a.incoming.bytes ⟨k,limit,pos⟩).trans
        (b.incoming.bytes ⟨k',by rwa [← sizeEq],by rwa [← sizeEq]⟩).symm
    · have zero := Nat.eq_zero_of_not_pos pos
      rw [payload,payload,← sizeEq,zero]
      rfl

end Discv5.OnFindNode.ARM64
