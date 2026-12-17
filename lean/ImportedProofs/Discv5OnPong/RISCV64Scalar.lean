import ImportedProofs.Discv5OnPong.RISCV64Comparable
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

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

theorem seqField_public (_same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 20))
    (h' : Handoff p base l code other s' u' (childPC base .msg_field) (sitePC base 20))
    (a : FieldArgs p l i.query 1 u) (b : FieldArgs p l i.query 1 u') :
    Discv5.Requirements.MsgField.RISCV64.PublicEq (view p u) (view p u') u u' (shape i.query) (shape i.query) :=
  ⟨Option.some.inj (a.pcReg.symm.trans ((h.pc.trans h'.pc.symm).trans b.pcReg)),
    a.header.trans b.header.symm,a.table.trans b.table.symm,a.index.trans b.index.symm,
    h.back.trans h'.back.symm,rfl⟩

theorem ipField_public (_same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 38))
    (h' : Handoff p base l code other s' u' (childPC base .msg_field) (sitePC base 38))
    (a : FieldArgs p l i.query 2 u) (b : FieldArgs p l i.query 2 u') :
    Discv5.Requirements.MsgField.RISCV64.PublicEq (view p u) (view p u') u u' (shape i.query) (shape i.query) :=
  ⟨Option.some.inj (a.pcReg.symm.trans ((h.pc.trans h'.pc.symm).trans b.pcReg)),
    a.header.trans b.header.symm,a.table.trans b.table.symm,a.index.trans b.index.symm,
    h.back.trans h'.back.symm,rfl⟩

theorem portField_public (_same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 51))
    (h' : Handoff p base l code other s' u' (childPC base .msg_field) (sitePC base 51))
    (a : FieldArgs p l i.query 3 u) (b : FieldArgs p l i.query 3 u') :
    Discv5.Requirements.MsgField.RISCV64.PublicEq (view p u) (view p u') u u' (shape i.query) (shape i.query) :=
  ⟨Option.some.inj (a.pcReg.symm.trans ((h.pc.trans h'.pc.symm).trans b.pcReg)),
    a.header.trans b.header.symm,a.table.trans b.table.symm,a.index.trans b.index.symm,
    h.back.trans h'.back.symm,rfl⟩

theorem seqItem_public (same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .item_uint) (sitePC base 23))
    (h' : Handoff p base l code other s' u' (childPC base .item_uint) (sitePC base 23))
    (a : ItemArgs p l i.query 1 u) (b : ItemArgs p l i.query 1 u')
    (o : Start p base l i d code initial) (o' : Start p base l i d' code other)
    (stable : Unchanged l (ramView p initial) (ramView p u))
    (stable' : Unchanged l (ramView p other) (ramView p u')) :
    ItemUInt.RISCV64.SamePublic (copyPlacement p) u u' := by
  refine ⟨a.work.trans b.work.symm,a.field.trans b.field.symm,h.back.trans h'.back.symm,h.sp.trans h'.sp.symm,?_⟩
  by_cases live : (field l i.query 1) = 0#64
  · simp only [a.field,live,ItemUInt.RISCV64.parsedBytes,ne_eq,not_true_eq_false,false_implies,
      false_and,and_self]
  obtain ⟨z,hit⟩ := Option.ne_none_iff_exists'.mp (show i.query.children[(1#64).toNat]? ≠ none from
    fun miss => live (field_missing l miss))
  have da := (a.incoming.child 1 z hit).2
  have db := (b.incoming.child 1 z hit).2
  have kind := da.kind.trans db.kind.symm
  have size (k : (ramView p u).read64 (field l i.query 1) = 1#64) :=
    (da.size k).trans (db.size (kind.symm.trans k)).symm
  refine ⟨?_,?_,?_⟩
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
    have limit : (width (ramView p u) (field l i.query 1)).toNat ≤ 16 := by omega
    constructor
    · rw [a.offset,b.offset]
      have left := (unchanged_scratch stable o.before.valid).inside
        (o.before.decoded.field_in (r := 1) o.before.valid live)
      have right := (unchanged_scratch stable' o'.before.valid).inside
        (o'.before.decoded.field_in (r := 1) o'.before.valid live)
      have eq := same.offsets 1 (by decide) live
      unfold OnPong.start at eq ⊢
      rw [left.word 8 (by simp),right.word 8 (by simp),eq]
    rw [a.payload,b.payload]
    by_cases pos : 0 < (width (ramView p u) (field l i.query 1)).toNat
    · exact (da.bytes ⟨k,limit,pos⟩).trans
        (db.bytes ⟨k',by rwa [← sizeEq],by rwa [← sizeEq]⟩).symm
    · have zero := Nat.eq_zero_of_not_pos pos
      rw [payload,payload,← sizeEq,zero]
      rfl

theorem portItem_public (same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .item_uint) (sitePC base 54))
    (h' : Handoff p base l code other s' u' (childPC base .item_uint) (sitePC base 54))
    (a : ItemArgs p l i.query 3 u) (b : ItemArgs p l i.query 3 u')
    (o : Start p base l i d code initial) (o' : Start p base l i d' code other)
    (stable : Unchanged l (ramView p initial) (ramView p u))
    (stable' : Unchanged l (ramView p other) (ramView p u')) :
    ItemUInt.RISCV64.SamePublic (copyPlacement p) u u' := by
  refine ⟨a.work.trans b.work.symm,a.field.trans b.field.symm,h.back.trans h'.back.symm,h.sp.trans h'.sp.symm,?_⟩
  by_cases live : (field l i.query 3) = 0#64
  · simp only [a.field,live,ItemUInt.RISCV64.parsedBytes,ne_eq,not_true_eq_false,false_implies,
      false_and,and_self]
  obtain ⟨z,hit⟩ := Option.ne_none_iff_exists'.mp (show i.query.children[(3#64).toNat]? ≠ none from
    fun miss => live (field_missing l miss))
  have da := (a.incoming.child 3 z hit).2
  have db := (b.incoming.child 3 z hit).2
  have kind := da.kind.trans db.kind.symm
  have size (k : (ramView p u).read64 (field l i.query 3) = 1#64) :=
    (da.size k).trans (db.size (kind.symm.trans k)).symm
  refine ⟨?_,?_,?_⟩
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
    have limit : (width (ramView p u) (field l i.query 3)).toNat ≤ 16 := by omega
    constructor
    · rw [a.offset,b.offset]
      have left := (unchanged_scratch stable o.before.valid).inside
        (o.before.decoded.field_in (r := 3) o.before.valid live)
      have right := (unchanged_scratch stable' o'.before.valid).inside
        (o'.before.decoded.field_in (r := 3) o'.before.valid live)
      have eq := same.offsets 3 (by decide) live
      unfold OnPong.start at eq ⊢
      rw [left.word 8 (by simp),right.word 8 (by simp),eq]
    rw [a.payload,b.payload]
    by_cases pos : 0 < (width (ramView p u) (field l i.query 3)).toNat
    · exact (da.bytes ⟨k,limit,pos⟩).trans
        (db.bytes ⟨k',by rwa [← sizeEq],by rwa [← sizeEq]⟩).symm
    · have zero := Nat.eq_zero_of_not_pos pos
      rw [payload,payload,← sizeEq,zero]
      rfl

theorem loadId_public (_same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .load_be) (sitePC base 28))
    (h' : Handoff p base l code other s' u' (childPC base .load_be) (sitePC base 28))
    (a : LoadArgs l u) (b : LoadArgs l u') :
    LoadBE.RISCV64.SamePublic u u' :=
  ⟨by rw [LoadBE.RISCV64.pointer,LoadBE.RISCV64.pointer,a.pointer,b.pointer],h.back.trans h'.back.symm,h.sp.trans h'.sp.symm⟩

end Discv5.OnPong.RISCV64
