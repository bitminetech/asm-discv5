import ImportedProofs.Discv5OnFindNode.X86_64Comparable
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

theorem field_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .msg_field) (sitePC initial.rip 10))
    (h' : Handoff l code other s' u' (childPC other.rip .msg_field) (sitePC other.rip 10))
    (a : FieldArgs l i.query u) (b : FieldArgs l i.query u') :
    Discv5.Requirements.MsgField.X86_64.PublicEq u u' (shape i.query) (shape i.query) :=
  ⟨(h.pc.trans ((congrArg (fun p => childPC p .msg_field) same.start).trans h'.pc.symm)),
    a.header.trans b.header.symm,a.table.trans b.table.symm,a.index.trans b.index.symm,
    h.back.trans ((congrArg (fun p => sitePC p 10) same.start).trans h'.back.symm),h.sp.trans h'.sp.symm,rfl⟩

theorem distance_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .log_distance) (sitePC initial.rip 74))
    (h' : Handoff l code other s' u' (childPC other.rip .log_distance) (sitePC other.rip 74))
    (a : LogArgs l i j u) (b : LogArgs l i j u') :
    LogDistance.X86_64.SamePublic u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .log_distance) same.start).trans h'.pc.symm)),
    a.left.trans b.left.symm,a.right.trans b.right.symm,h.sp.trans h'.sp.symm,
    h.back.trans ((congrArg (fun p => sitePC p 74) same.start).trans h'.back.symm),?_⟩
  intro k hk
  rw [a.left,a.right,b.left,b.right]
  rw [identity_word a.nodes.localId k hk,identity_word b.nodes.localId k hk,
    identity_word (a.nodes.peerId j a.fit a.activeSlot) k hk,
    identity_word (b.nodes.peerId j b.fit b.activeSlot) k hk]
  exact ⟨rfl,rfl⟩

theorem current_offset (o : Start l i d code initial) (child : OnFindNode.Child i.query j z)
    (stable : Preserved l (byteView initial.mem) (byteView u.mem)) :
    OnFindNode.start (byteView u.mem) (location l i.query j) =
      OnFindNode.start (byteView initial.mem) (location l i.query j) := by
  have v := o.before.valid
  have table : SameBytes (byteView initial.mem) (byteView u.mem) (itemsArea l) :=
    stable.work v (by have := v.room; omega) (by decide) (.inr (by decide))
  have data := table.inside (o.before.decoded.inside v)
  have fit := child_bounds child
  have cell := data.inside (descriptor_in j (Nat.lt_of_lt_of_le fit.1 fit.2.2) data.valid)
  exact cell.word 8 (by simp)

end Discv5.OnFindNode.X86_64
