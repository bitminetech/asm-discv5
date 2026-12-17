import ImportedProofs.Discv5OnPong.ARM64Comparable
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

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i d' code other}

theorem seqField_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .msg_field) (sitePC initial.pc 13))
    (h' : Handoff l code other s' u' (childPC other.pc .msg_field) (sitePC other.pc 13))
    (a : FieldArgs l i.query 1 u) (b : FieldArgs l i.query 1 u') :
    Discv5.Requirements.MsgField.ARM64.PublicEq u u' (shape i.query) (shape i.query) :=
  ⟨(h.pc.trans ((congrArg (fun p => childPC p .msg_field) same.start).trans h'.pc.symm)),
    a.header.trans b.header.symm,a.table.trans b.table.symm,a.index.trans b.index.symm,
    h.back.trans ((congrArg (fun p => sitePC p 13) same.start).trans h'.back.symm),rfl⟩

theorem ipField_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .msg_field) (sitePC initial.pc 31))
    (h' : Handoff l code other s' u' (childPC other.pc .msg_field) (sitePC other.pc 31))
    (a : FieldArgs l i.query 2 u) (b : FieldArgs l i.query 2 u') :
    Discv5.Requirements.MsgField.ARM64.PublicEq u u' (shape i.query) (shape i.query) :=
  ⟨(h.pc.trans ((congrArg (fun p => childPC p .msg_field) same.start).trans h'.pc.symm)),
    a.header.trans b.header.symm,a.table.trans b.table.symm,a.index.trans b.index.symm,
    h.back.trans ((congrArg (fun p => sitePC p 31) same.start).trans h'.back.symm),rfl⟩

theorem portField_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .msg_field) (sitePC initial.pc 44))
    (h' : Handoff l code other s' u' (childPC other.pc .msg_field) (sitePC other.pc 44))
    (a : FieldArgs l i.query 3 u) (b : FieldArgs l i.query 3 u') :
    Discv5.Requirements.MsgField.ARM64.PublicEq u u' (shape i.query) (shape i.query) :=
  ⟨(h.pc.trans ((congrArg (fun p => childPC p .msg_field) same.start).trans h'.pc.symm)),
    a.header.trans b.header.symm,a.table.trans b.table.symm,a.index.trans b.index.symm,
    h.back.trans ((congrArg (fun p => sitePC p 44) same.start).trans h'.back.symm),rfl⟩

theorem seqItem_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .item_uint) (sitePC initial.pc 16))
    (h' : Handoff l code other s' u' (childPC other.pc .item_uint) (sitePC other.pc 16))
    (a : ItemArgs l i.query 1 u) (b : ItemArgs l i.query 1 u')
    (o : Start l i d code initial) (o' : Start l i d' code other)
    (stable : Unchanged l initial.mem u.mem)
    (stable' : Unchanged l other.mem u'.mem) :
    ItemUInt.ARM64.SamePublic u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .item_uint) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
    h.back.trans ((congrArg (fun p => sitePC p 16) same.start).trans h'.back.symm),
    a.work.trans b.work.symm,a.field.trans b.field.symm,?_⟩
  by_cases live : (field l i.query 1) = 0#64
  · simp only [a.field,live,ItemUInt.ARM64.parsedBytes,ne_eq,not_true_eq_false,false_implies,
      false_and,and_self]
  obtain ⟨z,hit⟩ := Option.ne_none_iff_exists'.mp (show i.query.children[(1#64).toNat]? ≠ none from
    fun miss => live (field_missing l miss))
  have da := (a.incoming.child 1 z hit).2
  have db := (b.incoming.child 1 z hit).2
  have kind := da.kind.trans db.kind.symm
  have size (k : u.mem.read64 (field l i.query 1) = 1#64) :=
    (da.size k).trans (db.size (kind.symm.trans k)).symm
  refine ⟨?_,?_,?_⟩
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
    have limit : (width u.mem (field l i.query 1)).toNat ≤ 16 := by omega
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
    by_cases pos : 0 < (width u.mem (field l i.query 1)).toNat
    · exact (da.bytes ⟨k,limit,pos⟩).trans
        (db.bytes ⟨k',by rwa [← sizeEq],by rwa [← sizeEq]⟩).symm
    · have zero := Nat.eq_zero_of_not_pos pos
      rw [payload,payload,← sizeEq,zero]
      rfl

theorem portItem_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .item_uint) (sitePC initial.pc 47))
    (h' : Handoff l code other s' u' (childPC other.pc .item_uint) (sitePC other.pc 47))
    (a : ItemArgs l i.query 3 u) (b : ItemArgs l i.query 3 u')
    (o : Start l i d code initial) (o' : Start l i d' code other)
    (stable : Unchanged l initial.mem u.mem)
    (stable' : Unchanged l other.mem u'.mem) :
    ItemUInt.ARM64.SamePublic u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .item_uint) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
    h.back.trans ((congrArg (fun p => sitePC p 47) same.start).trans h'.back.symm),
    a.work.trans b.work.symm,a.field.trans b.field.symm,?_⟩
  by_cases live : (field l i.query 3) = 0#64
  · simp only [a.field,live,ItemUInt.ARM64.parsedBytes,ne_eq,not_true_eq_false,false_implies,
      false_and,and_self]
  obtain ⟨z,hit⟩ := Option.ne_none_iff_exists'.mp (show i.query.children[(3#64).toNat]? ≠ none from
    fun miss => live (field_missing l miss))
  have da := (a.incoming.child 3 z hit).2
  have db := (b.incoming.child 3 z hit).2
  have kind := da.kind.trans db.kind.symm
  have size (k : u.mem.read64 (field l i.query 3) = 1#64) :=
    (da.size k).trans (db.size (kind.symm.trans k)).symm
  refine ⟨?_,?_,?_⟩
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
    have limit : (width u.mem (field l i.query 3)).toNat ≤ 16 := by omega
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
    by_cases pos : 0 < (width u.mem (field l i.query 3)).toNat
    · exact (da.bytes ⟨k,limit,pos⟩).trans
        (db.bytes ⟨k',by rwa [← sizeEq],by rwa [← sizeEq]⟩).symm
    · have zero := Nat.eq_zero_of_not_pos pos
      rw [payload,payload,← sizeEq,zero]
      rfl

theorem loadId_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .load_be) (sitePC initial.pc 21))
    (h' : Handoff l code other s' u' (childPC other.pc .load_be) (sitePC other.pc 21))
    (a : LoadArgs l u) (b : LoadArgs l u') :
    LoadBE.ARM64.SamePublic u u' :=
  ⟨(h.pc.trans ((congrArg (fun p => childPC p .load_be) same.start).trans h'.pc.symm)),a.pointer.trans b.pointer.symm,
    h.sp.trans h'.sp.symm,h.back.trans ((congrArg (fun p => sitePC p 21) same.start).trans h'.back.symm)⟩

end Discv5.OnPong.ARM64
