import ImportedProofs.Discv5OnPong.Retire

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

open SendMessage (work_field slot_kept)

/-- The transport inputs outside the routing and request tables. -/
structure Transport (l : Layout) (m n : Memory) : Prop where
  work : SameBytes m n l.scratch
  source : SameBytes m n l.sourceId
  seed : SameBytes m n l.seed
  cursor : SameBytes m n l.cursor
  sessions : SameBytes m n l.sessionArea

theorem transport (v : l.Valid d) (scratch : SameBytes m n l.scratch)
    (state : SameBytes m n l.stateArea) : Transport l m n :=
  ⟨scratch,state.inside (offset_within v.state.1 (by change 72+32 ≤ 245392; decide) (by decide)),
    state.inside (offset_within v.state.1 (by change 112+32 ≤ 245392; decide) (by decide)),
    state.inside (Layout.cursor_inside v),state.inside (Layout.session_inside v)⟩

theorem Transport.core (h : Transport l m n) (v : l.Valid d) (old : Core m l d)
    (u : Nat) (cap : n.read64 l.actions.base = m.read64 l.actions.base)
    (offset : n.read64 (l.actions.base+8) = m.read64 (l.actions.base+8))
    (used : n.read64 (l.actions.base+16) = BitVec.ofNat 64 u) :
    Core n l {d with used := u} := by
  have room := v.room
  have pre : Within (workPrefix l) l.scratch := offset_within v.scratch.1 (by omega) (by decide)
  have word (k : Nat) (fit : k+8 ≤ 208) :
      n.read64 (l.scratch.base+BitVec.ofNat 64 k) = m.read64 (l.scratch.base+BitVec.ofNat 64 k) :=
    (work_field (h.work.inside pre) fit).first (Nat.le_refl 8)
  have size := word 0 (by decide)
  simp only [BitVec.add_zero] at size
  refine ⟨old.udp,(word 16 (by decide)).trans old.ptr,cap.trans old.capacity,
    used,(word 8 (by decide)).trans old.state,
    (word 24 (by decide)).trans old.now,h.source.initial_bytes (by change d.localId.toList.length ≤ 32; simp) old.source,
    ⟨fun k => (h.seed.octet k.val k.isLt).trans (old.random.seed k),(h.cursor.first (Nat.le_refl 8)).trans old.random.cursor⟩,
    ?_,size.trans old.size,offset.trans old.offset⟩
  intro k hk
  have stable := h.sessions.inside (Layout.slot_inside v hk)
  obtain ⟨sl,count,secret⟩ := old.slots k hk
  exact ⟨slot_kept stable sl,(stable.word 104 (Nat.le_refl 112)).trans count,
    (stable.inside (d := l.writeKey k) (Layout.slot_fields v hk).2.1).initial_bytes
      (by change (d.sessions k).writeKey.toList.length ≤ 16; simp) secret⟩

theorem Transport.same (h : Transport l m n) (v : l.Valid d) (old : Core m l d)
    (queue : SameBytes m n l.actions) : Core n l d := by
  have cap := v.capacity
  have size := v.queue
  exact h.core v old d.used (queue.first (by omega)) (queue.word 8 (by omega))
    ((queue.word 16 (by omega)).trans old.used)

end Discv5.OnPong
