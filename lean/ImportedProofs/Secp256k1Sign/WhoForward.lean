import ImportedProofs.Secp256k1Sign.WhoMark

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes SameBytes)
open SendMessage (Within Changes Generator offset_within offsets_apart)
open SendMessage.Layout (atOffset seed_regions cursor_inside slot_inside session_inside cursor_sessions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2000000
set_option maxRecDepth 34000

variable {i : Input} {j : Fin 32} {m n t : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray} {x y : Address}

open SendMessage (queueUsed queueRecord)
open RequestDispatch (Core Node Protected)

variable {out : PacketEncode.Output}

def forwarded (i : Input) (k : SessionKeys) (out : PacketEncode.Output) :=
  resendInput i k (enqueue i.send out.wire)

theorem Sealed.action_header (h : Sealed i k out m) (v : i.layout.Valid i.send) (input : i.Valid)
    (q : QueueResult i.mem m i.layout i.send out.wire) :
    m.read64 i.layout.actions.base = BitVec.ofNat 64 i.send.capacity ∧
    m.read64 (i.layout.actions.base + 8) = 24 ∧
    m.read64 (i.layout.actions.base + 16) = BitVec.ofNat 64 (forwarded i k out).used ∧
    (forwarded i k out).used % 8 = 0 ∧ 24 + (forwarded i k out).used ≤ i.send.capacity := by
  have full := v.queue
  have cap := v.capacity
  unfold QueueResult at q
  unfold forwarded resendInput
  by_cases room : sendLength out.wire ≤ i.send.capacity - 24 - i.send.used
  · rw [queue_fits room] at q ⊢
    have area := queue_record_region v h.packet room
    have front := offset_within (off := 0) (n := 16) v.actions.1 (by omega) (by decide)
    have kept : SameBytes i.mem m (atOffset i.layout.actions 0 16) := by
      refine ⟨front.1,?_⟩
      intro p hit
      apply q.2 p (front.2 p hit)
      · exact fun bad => offsets_apart (off := 0) (n := 16) (other := 16) (size := 8)
          v.actions.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,bad⟩
      · have len := (send_extent h.packet).1
        exact fun bad => offsets_apart (off := 0) (n := 16) (other := 24 + i.send.used)
          (size := sendLength out.wire) v.actions.1 (by omega) (by omega) (by decide)
          (by omega) _ ⟨hit,bad⟩
    have words : SameBytes i.mem m (⟨i.layout.actions.base,16⟩ : Region) := by
      simpa only [atOffset,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using kept
    exact ⟨(words.first (by change 8 ≤ 16; decide)).trans input.core.capacity,
      (words.word 8 (Nat.le_refl 16)).trans input.core.offset,q.1.1,area.2.2.2.2,area.2.2.2.1⟩
  · rw [queue_short (wire := out.wire) (i := i.send) (Nat.lt_of_not_le room)] at q ⊢
    exact ⟨(q.first (by omega)).trans input.core.capacity,(q.word 8 (by omega)).trans input.core.offset,
      (q.word 16 (by omega)).trans input.core.used,v.aligned.2,v.capacity⟩

theorem Sealed.forward (h : Sealed i k out m) (v : i.layout.Valid i.send) (input : i.Valid)
    (q : QueueResult i.mem m i.layout i.send out.wire) (stable : Protected i.layout m n) :
    i.layout.Valid (forwarded i k out) ∧ Core n i.layout (forwarded i k out) := by
  obtain ⟨cap,off,used,aligned,size⟩ := h.action_header v input q
  have valid : i.layout.Valid (forwarded i k out) :=
    ⟨v.state,v.scratch,v.actions,v.room,v.scratchFits,v.queue,⟨v.aligned.1,aligned⟩,
      size,v.capacityFits,v.stateScratch,v.stateActions,v.scratchActions,v.stackState,v.stackScratch,
      v.stackActions,v.stackRoom,v.stackTop,v.stackAlign,v.message⟩
  have ctx : SameBytes i.mem m (⟨i.layout.scratch.base,232⟩ : Region) := by
    simpa only [atOffset,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.state.context
  refine ⟨valid,stable.core valid ?_⟩
  exact ⟨input.core.udp,(ctx.word 16 (by change 16+8 ≤ 232; decide)).trans input.core.ptr,cap,used,
    (ctx.word 8 (by change 8+8 ≤ 232; decide)).trans input.core.state,
    (ctx.word 24 (by change 24+8 ≤ 232; decide)).trans input.core.now,h.state.source v input,
    ⟨h.state.generator.seed,h.state.generator.cursor⟩,h.state.slots (enqueue i.send out.wire),
    (ctx.first (by change 8 ≤ 232; decide)).trans input.core.size,off⟩

theorem Answered.node (h : Answered i j n) (input : i.Valid) (w : waiting i = some j.val)
    (k : SessionKeys) (out : PacketEncode.Output) : Node n (request i j.val) (forwarded i k out) := by
  have node := input.peer j.val w
  refine ⟨node.peer.transfer ?_,fun b => (h.endpoint b.val b.isLt).trans (node.endpoint b)⟩
  intro b hb
  exact h.id b (by simpa only [Vector.length_toList] using hb)

end Discv5.OnWhoareyou
