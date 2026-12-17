import ImportedProofs.Discv5OnFindNode.Retain

namespace Discv5.OnFindNode
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open NodesSend (selectorAt)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {q : Word} {k j : Nat}

open Reference.MsgField (EncodedTail recordAddress)
open Copy.ARM64 (readBytes readBytes_length)

variable {a : Query} {x : Item}

def idByte (id : LogDistance.NodeId) (index : Nat) : BitVec 8 :=
  id.extractLsb' ((31-index)*8) 8

def Identified (m : Memory) (q : Word) (id : LogDistance.NodeId) :=
  ∀ k < 32, m.read8 (q + BitVec.ofNat 64 k) = idByte id k

def nodeArea (l : Layout) (j : Nat) := atOffset l.stateArea (2096+448*j) 448

theorem member_eq (l : Layout) (j : Nat) : memberAt l j = (nodeArea l j).base := by
  unfold memberAt nodeArea atOffset
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem node_in (v : l.Valid d) (fit : j < 442) :
    Within (nodeArea l j) l.stateArea :=
  offset_within v.state.1 (by change 2096+448*j+448 ≤ 245392; omega) (by decide)

theorem member_nonzero (v : l.Valid d) (fit : j < 442) : memberAt l j ≠ 0#64 := by
  rw [member_eq]
  have val : (nodeArea l j).base.toNat = l.state.toNat + (2096+448*j) :=
    offset_nat v.state.1 (off := 2096+448*j) (n := 448)
      (by change 2096+448*j+448 ≤ 245392; omega) (by decide)
  intro eq
  rw [eq] at val
  change 0 = _ at val
  omega

theorem member_step (l : Layout) (j : Nat) : memberAt l j + 448 = memberAt l (j+1) := by
  rw [memberAt,memberAt,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

structure Routing (l : Layout) (i : Input) (m : Memory) : Prop where
  localId : Identified m (l.state+72#64) i.table.localId
  marker : ∀ j < 442, m.read8 (memberAt l j+104#64) = (i.table.slots j).marker
  live : ∀ j < 442, (i.table.slots j).marker = 1 →
    m.read8 (memberAt l j+106#64) = (i.table.slots j).live
  peerId : ∀ j < 442, active i j → Identified m (memberAt l j) (i.table.slots j).id

theorem Routing.keep (h : Routing l i m) (v : l.Valid d) (state : SameBytes m n l.stateArea) :
    Routing l i n := by
  have slot (j : Nat) (fit : j < 442) : SameBytes m n ⟨memberAt l j,448⟩ := by
    rw [member_eq]
    exact state.inside (node_in v fit)
  refine ⟨?_,fun j fit => ((slot j fit).octet 104 (by simp)).trans (h.marker j fit),
    fun j fit hit => ((slot j fit).octet 106 (by simp)).trans (h.live j fit hit),?_⟩
  · intro k fit
    have src := state.slice (off := 72) (len := 32) (by change 72+32 ≤ 245392; decide)
    exact (src.octet k fit).trans (h.localId k fit)
  · intro j fit hit k lim
    exact ((slot j fit).octet k (Nat.lt_trans lim (by change 32 < 448; decide))).trans
      (h.peerId j fit hit k lim)

theorem outside_sessions (v : l.Valid d) {off len : Nat}
    (low : 144+8 ≤ off) (high : off+len ≤ 200112) (pos : 0 < len) :
    (atOffset l.stateArea off len).Disjoint l.cursor ∧
      (atOffset l.stateArea off len).Disjoint l.sessionArea := by
  exact ⟨SendMessage.disjoint_flip
    (offsets_apart v.state.1 low (by change off+len ≤ 245392; omega) (by decide) pos),
    offsets_apart v.state.1 high (by change 200112+112*256 ≤ 245392; decide) pos (by decide)⟩

theorem independent (v : l.Valid d) {x : Selector} (ok : Recognized i x) :
    NodesPack.Independent l (record l i x) := by
  cases x with
  | localRecord =>
    have a := outside_sessions v (off := 184) (len := 8) (by decide) (by decide) (by decide)
    have b := outside_sessions v (off := 192) (len := 300) (by decide) (by decide) (by decide)
    exact ⟨a.1,a.2,b⟩
  | member j =>
    have bound : j < 442 := ok.1
    have nz := member_nonzero v bound
    have a := outside_sessions v (off := 2096+448*j+136) (len := 8) (by omega) (by omega) (by decide)
    have b := outside_sessions v (off := 2096+448*j+144) (len := 300) (by omega) (by omega) (by decide)
    have len : (record l i (.member j)).lenAddr l = (atOffset l.stateArea (2096+448*j+136) 8).base := by
      simp only [NodesSend.Record.lenAddr,NodesSend.Record.base,record,selection,if_neg nz]
      simp only [memberAt,atOffset,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    have ptr : (record l i (.member j)).ptr l = (atOffset l.stateArea (2096+448*j+144) 300).base := by
      simp only [NodesSend.Record.ptr,NodesSend.Record.base,record,selection,if_neg nz]
      simp only [memberAt,atOffset,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    unfold NodesPack.Independent
    rw [len,ptr]
    exact ⟨a.1,a.2,b⟩

end Discv5.OnFindNode
