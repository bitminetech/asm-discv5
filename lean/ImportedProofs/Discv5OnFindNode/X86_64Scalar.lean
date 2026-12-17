import ImportedProofs.Discv5OnFindNode.X86_64Match
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}
variable {auth : MsgFinish.X86_64.Authority}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

theorem item_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .item_uint) (sitePC initial.rip 31))
    (h' : Handoff l code other s' u' (childPC other.rip .item_uint) (sitePC other.rip 31))
    (a : ItemArgs l (location l i.query j) z u) (b : ItemArgs l (location l i.query j) z u')
    (o : Start l i d code initial) (o' : Start l i d' code other)
    (child : OnFindNode.Child i.query j z)
    (stable : Preserved l (byteView initial.mem) (byteView u.mem))
    (stable' : Preserved l (byteView other.mem) (byteView u'.mem)) :
    ItemUInt.X86_64.SamePublic u u' := by
  have kind := a.incoming.kind.trans b.incoming.kind.symm
  have size (k : (byteView u.mem).read64 (location l i.query j) = 1#64) :=
    (a.incoming.size k).trans (b.incoming.size (kind.symm.trans k)).symm
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .item_uint) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
    h.back.trans ((congrArg (fun p => sitePC p 31) same.start).trans h'.back.symm),
    a.work.trans b.work.symm,a.field.trans b.field.symm,?_,?_,?_⟩
  · intro _
    rw [a.kind,b.kind,kind]
  · intro _ k
    rw [a.kind] at k
    rw [a.size,b.size,size k]
  · intro parsed
    rw [ItemUInt.X86_64.parsedBytes,a.kind,a.size] at parsed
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
    by_cases pos : 0 < (width (byteView u.mem) (location l i.query j)).toNat
    · exact (a.incoming.bytes ⟨k,limit,pos⟩).trans
        (b.incoming.bytes ⟨k',by rwa [← sizeEq],by rwa [← sizeEq]⟩).symm
    · have zero := Nat.eq_zero_of_not_pos pos
      rw [payload,payload,← sizeEq,zero]
      rfl

end Discv5.OnFindNode.X86_64
