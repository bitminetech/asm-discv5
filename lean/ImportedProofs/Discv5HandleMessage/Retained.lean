import ImportedProofs.Discv5OnPing.Source
import ImportedProofs.Discv5HandleMessage.Handlers

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 325000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}

open PacketEncode (SameBytes)
open SendMessage (Within offset_within slot_kept generator_preserved)
open Crypto.Baseline (Region)
variable {id : ByteArray} {d : SendMessage.Input} {n t : Memory}

theorem Stored.incoming (h : Stored l m body id xs) :
    OnPing.Table.Incoming m l ⟨24,.bytes id :: xs⟩ := by
  obtain ⟨_,_,tableData,root⟩ := h.rows
  obtain ⟨kind,items,_⟩ := nested tableData.well tableData.well.nonempty root
  refine ⟨items ▸ tableData.layout kind,?_⟩
  intro present byte short pos
  let a := table (.bytes id :: xs)
  change OnPong.field l a 1 ≠ 0#64 at present
  change m.read64 (OnPong.field l a 1) = 1#64 at byte
  change (OnPong.width m (OnPong.field l a 1)).toNat ≤ 8 at short
  change 0 < (OnPong.width m (OnPong.field l a 1)).toNat at pos
  change (OnPong.start m (OnPong.field l a 1)).toNat +
    (OnPong.width m (OnPong.field l a 1)).toNat ≤ 1280
  cases hit : a.children[(1#64).toNat]? with
  | none => exact False.elim (present (OnPong.field_missing (a := a) (r := 1#64) l hit))
  | some x =>
    have data := (h.pong.child 1 x hit).2
    exact data.extent ⟨byte,le_trans short (by decide),pos⟩

/-- Decoder and identifier work leave these inputs intact. The ID slot
    immediately after the endpoint is deliberately outside this frame. -/
structure Retained (l : Layout) (m n : Memory) : Prop where
  state : SameBytes m n l.stateArea
  actions : SameBytes m n l.actions
  header : SameBytes m n ⟨l.scratch.base,64⟩
  sender : SameBytes m n ⟨l.scratch.base+176,32⟩

namespace Retained
variable (h : Retained l m n)
include h

theorem trans (g : Retained l n t) : Retained l m t :=
  ⟨h.state.trans g.state,h.actions.trans g.actions,h.header.trans g.header,h.sender.trans g.sender⟩

theorem endpoint : SameBytes m n ⟨l.scratch.base+32,32⟩ :=
  h.header.slice (off := 32) (len := 32) (show 32+32 ≤ 64 by decide)

theorem before (v : l.Valid d) (reply : l.origin = .reply) (source : Reply.Before m l d) :
    Reply.Before n l d := by
  have enough : 24 ≤ l.actions.bytes := by rw [v.queue]; have := v.capacity; omega
  have slots (k : Nat) (hk : k < 256) : SameBytes m n (l.slot k) :=
    h.state.inside ((Layout.slot_inside v hk).trans (Layout.session_inside v))
  have src : Within l.sourceId l.stateArea :=
    offset_within v.state.1 (by change 72+32 ≤ 245392; decide) (by decide)
  have header (k : Nat) (fit : k+8 ≤ 64) :
      n.read64 (l.scratch.base+BitVec.ofNat 64 k) = m.read64 (l.scratch.base+BitVec.ofNat 64 k) :=
    h.header.word k fit
  refine ⟨source.udp,⟨(header 16 (by decide)).trans source.queue.ptr,
    (h.actions.first (by omega)).trans source.queue.capacity,
    (h.actions.word 16 enough).trans source.queue.used,?_⟩,
    (header 8 (by decide)).trans source.state,(header 24 (by decide)).trans source.now,?_,
    (h.state.inside (d := l.sourceId) src).initial_bytes
      (by change d.localId.toList.length ≤ 32; simp) source.source,
    generator_preserved v source.random h.state,
    fun k hk => slot_kept (slots k hk) (source.slots k hk),
    fun k hk => ((slots k hk).word 104 (Nat.le_refl 112)).trans (source.counter k hk),
    fun k hk => (h.state.inside (d := l.writeKey k) (Layout.field_state v hk).2.1).initial_bytes
      (by change (d.sessions k).writeKey.toList.length ≤ 16; simp) (source.key k hk),
    (h.header.first (show 8 ≤ 64 by decide)).trans source.size,(h.actions.word 8 (by omega)).trans source.offset⟩
  · intro k
    have same : SameBytes m n l.endpoint := by rw [Layout.endpoint,reply]; exact h.endpoint
    exact (same.octet k.val (by rw [Layout.endpoint,reply]; exact k.isLt)).trans (source.queue.endpoint k)
  · have same : SameBytes m n l.target := by rw [Layout.target,reply]; exact h.sender
    exact same.initial_bytes (by rw [Layout.target,reply]; change d.peer.toList.length ≤ 32; simp) source.peer

theorem source {r : OnPing.Request} (old : OnPing.Source m l r) :
    OnPing.Source n l r := by
  have p := h.endpoint
  have bytes : SameBytes m n ⟨OnPing.sender l+16#64,16⟩ :=
    p.slice (off := 16) (len := 16) (show 16+16 ≤ 32 by decide)
  refine ⟨(h.state.word 104 (show 104+8 ≤ 245392 by decide)).trans old.sequence,
    (p.first (show 8 ≤ 32 by decide)).trans old.port,(p.word 8 (show 8+8 ≤ 32 by decide)).trans old.family,?_⟩
  apply Eq.trans _ old.ip
  apply List.ext_getElem
  · rw [readBytes_length,readBytes_length]
  intro k hk _
  rw [readBytes_length,OnPing.address_length] at hk
  have hit : k < r.address.length := by rw [OnPing.address_length]; exact hk
  rw [Reply.read_index _ _ _ _ hit,Reply.read_index _ _ _ _ hit]
  exact bytes.octet k (by change k < 16; split at hk <;> omega)

end Retained
end Discv5.HandleMessage
