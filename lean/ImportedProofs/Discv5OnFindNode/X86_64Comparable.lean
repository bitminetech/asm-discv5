import ImportedProofs.Discv5OnFindNode.X86_64Contract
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

open Discv5.NodeAdd.X86_64 (spillAddress)

structure Comparable (c : Driver l i d code initial)
    (c' : Driver l i d' code other) : Prop where
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp
  offsets : ∀ j z, OnFindNode.Child i.query j z →
    (describe z).kind = 1#64 → (describe z).length.toNat ≤ 8 →
    OnFindNode.start (byteView initial.mem) (location l i.query j) =
      OnFindNode.start (byteView other.mem) (location l i.query j)
  measure : ∀ n g, (.emit n g) ∈ NodesPack.script 0 (measure l i) →
    SendMessage.PublicChoice (NodesPack.feed d (measure l i) n) (NodesPack.feed d' (measure l i) n) ∧
    (c.measure n).bind = (c'.measure n).bind
  send : ∀ n g, (.emit n g) ∈ NodesPack.script 1 (response l i) →
    SendMessage.PublicChoice (NodesPack.feed d (response l i) n) (NodesPack.feed d' (response l i) n) ∧
    (c.send n).bind = (c'.send n).bind

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

theorem local_trace (same : Comparable c c') :
    (startTrace initial) = (startTrace other) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  have localOp : observe (afterPush initial 6) (instructionAt 6) =
      observe (afterPush other 6) (instructionAt 6) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [same.start]
  rw [startTrace,startTrace,localOp]
  simp only [prologueTrace,prologueEvent,spillAddress,finishTrace,popTrace,popEvent,
    ptr,same.start,and_self]


theorem measure_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .nodes_pack) (sitePC initial.rip 87))
    (h' : Handoff l code other s' u' (childPC other.rip .nodes_pack) (sitePC other.rip 87)) :
    NodesPack.X86_64.Comparable 0 c.measure c'.measure u u' :=
  ⟨same.measure,(h.pc.trans ((congrArg (fun p => childPC p .nodes_pack) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm⟩

theorem send_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .nodes_pack) (sitePC initial.rip 92))
    (h' : Handoff l code other s' u' (childPC other.rip .nodes_pack) (sitePC other.rip 92)) :
    NodesPack.X86_64.Comparable 1 c.send c'.send u u' :=
  ⟨same.send,(h.pc.trans ((congrArg (fun p => childPC p .nodes_pack) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm⟩

end Discv5.OnFindNode.X86_64
