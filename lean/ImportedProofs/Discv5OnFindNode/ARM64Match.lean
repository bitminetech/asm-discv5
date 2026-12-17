import ImportedProofs.Discv5OnFindNode.ARM64Comparable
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

theorem field_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .msg_field) (sitePC initial.pc 10))
    (h' : Handoff l code other s' u' (childPC other.pc .msg_field) (sitePC other.pc 10))
    (a : FieldArgs l i.query u) (b : FieldArgs l i.query u') :
    Discv5.Requirements.MsgField.ARM64.PublicEq u u' (shape i.query) (shape i.query) :=
  ⟨(h.pc.trans ((congrArg (fun p => childPC p .msg_field) same.start).trans h'.pc.symm)),
    a.header.trans b.header.symm,a.table.trans b.table.symm,a.index.trans b.index.symm,
    h.back.trans ((congrArg (fun p => sitePC p 10) same.start).trans h'.back.symm),rfl⟩

theorem distance_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .log_distance) (sitePC initial.pc 81))
    (h' : Handoff l code other s' u' (childPC other.pc .log_distance) (sitePC other.pc 81))
    (a : LogArgs l i j u) (b : LogArgs l i j u') :
    LogDistance.ARM64.SamePublic u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .log_distance) same.start).trans h'.pc.symm)),
    a.left.trans b.left.symm,a.right.trans b.right.symm,h.sp.trans h'.sp.symm,
    h.back.trans ((congrArg (fun p => sitePC p 81) same.start).trans h'.back.symm),?_⟩
  intro k hk
  simp only [LogDistance.ARM64.leftBuffer,LogDistance.ARM64.rightBuffer]
  rw [a.left,a.right,b.left,b.right]
  rw [identity_word a.nodes.localId k hk,identity_word b.nodes.localId k hk,
    identity_word (a.nodes.peerId j a.fit a.activeSlot) k hk,
    identity_word (b.nodes.peerId j b.fit b.activeSlot) k hk]
  exact ⟨rfl,rfl⟩

theorem current_offset (o : Start l i d code initial) (child : OnFindNode.Child i.query j z)
    (stable : Preserved l initial.mem u.mem) :
    OnFindNode.start u.mem (location l i.query j) =
      OnFindNode.start initial.mem (location l i.query j) := by
  have v := o.before.valid
  have table : SameBytes initial.mem u.mem (itemsArea l) :=
    stable.work v (by have := v.room; omega) (by decide) (.inr (by decide))
  have data := table.inside (o.before.decoded.inside v)
  have fit := child_bounds child
  have cell := data.inside (descriptor_in j (Nat.lt_of_lt_of_le fit.1 fit.2.2) data.valid)
  exact cell.word 8 (by simp)

end Discv5.OnFindNode.ARM64
