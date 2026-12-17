import ImportedProofs.Discv5OnPong.Domain

namespace Discv5.OnPong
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

open LookupAdvance (Unchanged lookupArea)
open RequestEnd (nodeAreaAt node_inside)

variable {code : Address → Prop}

theorem row_same {slot : RequestMatch.Slot} (h : Agrees (row m q) slot)
    (same : SameBytes m n ⟨q,152⟩) : Agrees (row n q) slot := by
  refine ⟨(same.octet 124 (by simp)).trans h.marker,(same.octet 125 (by simp)).trans h.kind,
    (same.word 104 (by simp)).trans h.id,fun j hj => (same.octet j (by simp; omega)).trans (h.peer j hj),?_⟩
  intro j hj
  have eq := same.octet (72+j) (by simp; omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
  exact eq.trans (h.endpoint j hj)

theorem same_node (h : Node m q d) (same : SameBytes m n ⟨q,104⟩) : Node n q d := by
  refine ⟨same.initial_bytes (by change d.peer.toList.length ≤ 104; simp) h.peer,?_⟩
  intro k
  have eq := same.octet (72+k.val) (by change 72+k.val < 104; omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
  exact eq.trans (h.endpoint k)

theorem Routing.keep (h : Routing l i d m) (v : l.Valid d) (same : SameBytes m n l.stateArea) :
    Routing l i d n := by
  have slot (j : Nat) (hj : j < 32) := same.inside (record_inside v hj)
  have peer (k : Nat) (hk : k < NodeFind.slotCount) := same.inside (member_in v hk)
  refine ⟨fun j hj => row_same (h.slots j hj) (slot j hj),
    fun j hj used kind => ((slot j hj).octet 126 (by change 126 < 152; decide)).trans
      (h.checks j hj used kind),?_,fun k hk =>
        ((peer k hk).word 112 (by simp)).trans (h.stored k hk),?_⟩
  · intro k hk
    have eq := peer k hk
    have old := h.peers k hk
    exact ⟨fun j hj => (eq.octet j (by simp; omega)).trans (old.id j hj),
      (eq.octet 104 (by simp)).trans old.marker,(eq.octet 105 (by simp)).trans old.bucket,
      (eq.octet 106 (by simp)).trans old.live,(eq.octet 107 (by simp)).trans old.failures,
      (eq.word 120 (by simp)).trans old.added⟩
  · intro seq j hit k newer
    have eq := peer k (refresh_valid newer).1
    apply same_node (h.destination seq j hit k newer)
    have cut := offset_within (off := 0) (n := 104) eq.valid (by simp) (by decide)
    simpa [atOffset] using eq.inside cut

theorem input_id (h : SameBytes m n ⟨q,32⟩) {sender : Nat → BitVec 8}
    (base : SameId (bytesAt m q) sender) : SameId (bytesAt n q) sender :=
  fun j hj => (h.octet j hj).trans (base j hj)

theorem Supplied.keep (h : Supplied l i d m) (same : Unchanged l m n) : Supplied l i d n := by
  have v := h.valid
  have stable := unchanged_scratch same v
  have room := v.room
  have pre : Within (workPrefix l) l.scratch := offset_within v.scratch.1 (by omega) (by decide)
  have protectedData : Protected l m n :=
    ⟨stable.inside pre,⟨v.actions.1,fun q b => same q (.inr (.inr b))⟩,
      fun q b _ _ => same q (.inl b)⟩
  have arg (off : Nat) (fit : off+32 ≤ l.scratch.bytes) :=
    stable.inside (offset_within v.scratch.1 fit (by decide : 0 < 32))
  have bytes := stable.inside (offset_within v.scratch.1 (off := 64) (n := 8) (by omega) (by decide))
  refine ⟨v,protectedData.core v h.data,h.decoded.keep v stable,h.routing.keep v (same.state v),
    (congrArg BitVec.toNat (stable.word 72 (by omega))).trans h.size,h.bounded,?_,
    input_id (arg 176 (by omega)) h.sender,input_id (arg 32 (by omega)) h.source⟩
  intro full
  apply Eq.trans _ (h.id full)
  unfold readId
  apply congrArg (List.map UInt8.ofBitVec)
  apply List.ext_getElem
  · rw [readBytes_length,readBytes_length]
  intro j hj _
  rw [readBytes_length] at hj
  rw [Reply.read_index _ _ _ _ hj,Reply.read_index _ _ _ _ hj]
  exact bytes.octet j hj

end Discv5.OnPong
