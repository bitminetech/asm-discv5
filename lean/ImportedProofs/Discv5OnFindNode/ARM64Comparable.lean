import ImportedProofs.Discv5OnFindNode.ARM64Contract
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

open Discv5.Bucket.ARM64 (saveTrace)

structure Comparable (c : Driver l i d code initial)
    (c' : Driver l i d' code other) : Prop where
  start : initial.pc = other.pc
  stack : initial.sp = other.sp
  offsets : ∀ j z, OnFindNode.Child i.query j z →
    (describe z).kind = 1#64 → (describe z).length.toNat ≤ 8 →
    OnFindNode.start initial.mem (location l i.query j) =
      OnFindNode.start other.mem (location l i.query j)
  measure : ∀ n g, (.emit n g) ∈ NodesPack.script 0 (measure l i) →
    SendMessage.PublicChoice (NodesPack.feed d (measure l i) n) (NodesPack.feed d' (measure l i) n) ∧
    (c.measure n).bind = (c'.measure n).bind
  send : ∀ n g, (.emit n g) ∈ NodesPack.script 1 (response l i) →
    SendMessage.PublicChoice (NodesPack.feed d (response l i) n) (NodesPack.feed d' (response l i) n) ∧
    (c.send n).bind = (c'.send n).bind

variable {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i d' code other}

theorem local_trace (same : Comparable c c') :
    (startTrace initial) = (startTrace other) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,and_self]


theorem measure_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .nodes_pack) (sitePC initial.pc 96))
    (h' : Handoff l code other s' u' (childPC other.pc .nodes_pack) (sitePC other.pc 96)) :
    NodesPack.ARM64.Comparable 0 c.measure c'.measure u u' :=
  ⟨same.measure,(h.pc.trans ((congrArg (fun p => childPC p .nodes_pack) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm⟩

theorem send_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .nodes_pack) (sitePC initial.pc 101))
    (h' : Handoff l code other s' u' (childPC other.pc .nodes_pack) (sitePC other.pc 101)) :
    NodesPack.ARM64.Comparable 1 c.send c'.send u u' :=
  ⟨same.send,(h.pc.trans ((congrArg (fun p => childPC p .nodes_pack) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm⟩

end Discv5.OnFindNode.ARM64
