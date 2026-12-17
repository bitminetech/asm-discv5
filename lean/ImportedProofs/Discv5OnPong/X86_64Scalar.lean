import ImportedProofs.Discv5OnPong.X86_64Comparable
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

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

theorem seqField_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .msg_field) (sitePC initial.rip 12))
    (h' : Handoff l code other s' u' (childPC other.rip .msg_field) (sitePC other.rip 12))
    (a : FieldArgs l i.query 1 u) (b : FieldArgs l i.query 1 u') :
    Discv5.Requirements.MsgField.X86_64.PublicEq u u' (shape i.query) (shape i.query) :=
  ⟨(h.pc.trans ((congrArg (fun p => childPC p .msg_field) same.start).trans h'.pc.symm)),
    a.header.trans b.header.symm,a.table.trans b.table.symm,a.index.trans b.index.symm,
    h.back.trans ((congrArg (fun p => sitePC p 12) same.start).trans h'.back.symm),h.sp.trans h'.sp.symm,rfl⟩

theorem ipField_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .msg_field) (sitePC initial.rip 32))
    (h' : Handoff l code other s' u' (childPC other.rip .msg_field) (sitePC other.rip 32))
    (a : FieldArgs l i.query 2 u) (b : FieldArgs l i.query 2 u') :
    Discv5.Requirements.MsgField.X86_64.PublicEq u u' (shape i.query) (shape i.query) :=
  ⟨(h.pc.trans ((congrArg (fun p => childPC p .msg_field) same.start).trans h'.pc.symm)),
    a.header.trans b.header.symm,a.table.trans b.table.symm,a.index.trans b.index.symm,
    h.back.trans ((congrArg (fun p => sitePC p 32) same.start).trans h'.back.symm),h.sp.trans h'.sp.symm,rfl⟩

theorem portField_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .msg_field) (sitePC initial.rip 45))
    (h' : Handoff l code other s' u' (childPC other.rip .msg_field) (sitePC other.rip 45))
    (a : FieldArgs l i.query 3 u) (b : FieldArgs l i.query 3 u') :
    Discv5.Requirements.MsgField.X86_64.PublicEq u u' (shape i.query) (shape i.query) :=
  ⟨(h.pc.trans ((congrArg (fun p => childPC p .msg_field) same.start).trans h'.pc.symm)),
    a.header.trans b.header.symm,a.table.trans b.table.symm,a.index.trans b.index.symm,
    h.back.trans ((congrArg (fun p => sitePC p 45) same.start).trans h'.back.symm),h.sp.trans h'.sp.symm,rfl⟩

theorem seqItem_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .item_uint) (sitePC initial.rip 15))
    (h' : Handoff l code other s' u' (childPC other.rip .item_uint) (sitePC other.rip 15))
    (a : ItemArgs l i.query 1 u) (b : ItemArgs l i.query 1 u')
    (o : Start l i d code initial) (o' : Start l i d' code other)
    (stable : Unchanged l (byteView initial.mem) (byteView u.mem))
    (stable' : Unchanged l (byteView other.mem) (byteView u'.mem)) :
    ItemUInt.X86_64.SamePublic u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .item_uint) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
    h.back.trans ((congrArg (fun p => sitePC p 15) same.start).trans h'.back.symm),
    a.work.trans b.work.symm,a.field.trans b.field.symm,?_⟩
  by_cases live : (field l i.query 1) = 0#64
  · simp only [a.field,live,ItemUInt.X86_64.parsedBytes,ne_eq,not_true_eq_false,false_implies,
      false_and,and_self]
  obtain ⟨z,hit⟩ := Option.ne_none_iff_exists'.mp (show i.query.children[(1#64).toNat]? ≠ none from
    fun miss => live (field_missing l miss))
  have da := (a.incoming.child 1 z hit).2
  have db := (b.incoming.child 1 z hit).2
  have kind := da.kind.trans db.kind.symm
  have size (k : (byteView u.mem).read64 (field l i.query 1) = 1#64) :=
    (da.size k).trans (db.size (kind.symm.trans k)).symm
  refine ⟨?_,?_,?_⟩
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
    have limit : (width (byteView u.mem) (field l i.query 1)).toNat ≤ 16 := by omega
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
    by_cases pos : 0 < (width (byteView u.mem) (field l i.query 1)).toNat
    · exact (da.bytes ⟨k,limit,pos⟩).trans
        (db.bytes ⟨k',by rwa [← sizeEq],by rwa [← sizeEq]⟩).symm
    · have zero := Nat.eq_zero_of_not_pos pos
      rw [payload,payload,← sizeEq,zero]
      rfl

theorem portItem_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .item_uint) (sitePC initial.rip 48))
    (h' : Handoff l code other s' u' (childPC other.rip .item_uint) (sitePC other.rip 48))
    (a : ItemArgs l i.query 3 u) (b : ItemArgs l i.query 3 u')
    (o : Start l i d code initial) (o' : Start l i d' code other)
    (stable : Unchanged l (byteView initial.mem) (byteView u.mem))
    (stable' : Unchanged l (byteView other.mem) (byteView u'.mem)) :
    ItemUInt.X86_64.SamePublic u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .item_uint) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
    h.back.trans ((congrArg (fun p => sitePC p 48) same.start).trans h'.back.symm),
    a.work.trans b.work.symm,a.field.trans b.field.symm,?_⟩
  by_cases live : (field l i.query 3) = 0#64
  · simp only [a.field,live,ItemUInt.X86_64.parsedBytes,ne_eq,not_true_eq_false,false_implies,
      false_and,and_self]
  obtain ⟨z,hit⟩ := Option.ne_none_iff_exists'.mp (show i.query.children[(3#64).toNat]? ≠ none from
    fun miss => live (field_missing l miss))
  have da := (a.incoming.child 3 z hit).2
  have db := (b.incoming.child 3 z hit).2
  have kind := da.kind.trans db.kind.symm
  have size (k : (byteView u.mem).read64 (field l i.query 3) = 1#64) :=
    (da.size k).trans (db.size (kind.symm.trans k)).symm
  refine ⟨?_,?_,?_⟩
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
    have limit : (width (byteView u.mem) (field l i.query 3)).toNat ≤ 16 := by omega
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
    by_cases pos : 0 < (width (byteView u.mem) (field l i.query 3)).toNat
    · exact (da.bytes ⟨k,limit,pos⟩).trans
        (db.bytes ⟨k',by rwa [← sizeEq],by rwa [← sizeEq]⟩).symm
    · have zero := Nat.eq_zero_of_not_pos pos
      rw [payload,payload,← sizeEq,zero]
      rfl

theorem loadId_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .load_be) (sitePC initial.rip 21))
    (h' : Handoff l code other s' u' (childPC other.rip .load_be) (sitePC other.rip 21))
    (a : LoadArgs l u) (b : LoadArgs l u') :
    LoadBE.X86_64.SamePublic u u' :=
  ⟨(h.pc.trans ((congrArg (fun p => childPC p .load_be) same.start).trans h'.pc.symm)),a.pointer.trans b.pointer.symm,
    h.sp.trans h'.sp.symm,h.back.trans ((congrArg (fun p => sitePC p 21) same.start).trans h'.back.symm)⟩

end Discv5.OnPong.X86_64
