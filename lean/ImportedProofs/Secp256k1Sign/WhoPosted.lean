import ImportedProofs.Secp256k1Sign.WhoForward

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

open RequestDispatch (Core Node Protected record record_inside marker_same Space Patch)
open RequestsResend (Counts Round)
variable {out : PacketEncode.Output} {code : Address → Prop} {r : Memory}

structure Posted (i : Input) (j : Fin 32) (k : SessionKeys) (out : PacketEncode.Output)
    (m n : Memory) : Prop where
  wire : Outbound m i.layout out.wire
  queue : QueueResult i.mem m i.layout i.send out.wire
  unchanged : SameBytes m n i.layout.actions
  answer : Answered i j n
  valid : i.layout.Valid (forwarded i k out)
  core : Core n i.layout (forwarded i k out)
  node : Node n (request i j.val) (forwarded i k out)
  counts : Counts i.layout n

theorem Sealed.post (h : Sealed i k out m) (g : Space i.layout i.send code)
    (input : i.Valid) (w : waiting i = some j.val) (c : Counts i.layout i.mem)
    (queue : QueueResult i.mem m i.layout i.send out.wire)
    (copy : RequestDispatch.Copied i.layout code (request i j.val + 112) i.layout.nonce.base 12 m n)
    (mark : Patch i.layout code n r j 124 1 2)
    (deadline : Patch i.layout code r t j 128 8 (r.read64 (i.layout.scratch.base + 24) + 1000)) :
    Posted i j k out m t := by
  obtain ⟨answer,protectedBytes⟩ := h.answer g input w copy mark deadline
  obtain ⟨valid,core⟩ := h.forward g.valid input queue protectedBytes
  exact ⟨h.packet,queue,protectedBytes.queue,answer,valid,core,answer.node input w _ _,answer.counts c⟩

theorem Answered.keep (h : Answered i j n) (v : i.layout.Valid i.send)
    (state : SameBytes n t i.layout.stateArea) : Answered i j t := by
  have slot := state.inside (d := record i.layout j.val) (record_inside v j.isLt)
  have seq := offset_within (off := 104) (n := 8) v.state.1 (by change 104+8 ≤ 245392; decide) (by decide)
  refine ⟨⟨fun b hb => (slot.octet b (by change b < 152; omega)).trans (h.id b hb),
    ?_,(marker_same slot).trans h.answered,
    fun a ne => (h.other a ne).trans (state.inside (record_inside v a.isLt)),
    h.seq.trans (state.inside seq)⟩,h.challenge.transfer ?_,
    (slot.word 128 (by change 128+8 ≤ 152; decide)).trans h.deadline,
    fun b hb gap => (slot.octet b hb).trans (h.fixed b hb gap)⟩
  · intro b hb
    have byte := slot.octet (72+b) (by change 72+b < 152; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at byte
    exact byte.trans (h.endpoint b hb)
  · intro b hb
    have small : b < 12 := by simpa using hb
    have byte := slot.octet (112+b) (by change 112+b < 152; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at byte
    exact byte

theorem Posted.keep (h : Posted i j k out m n) (v : i.layout.Valid i.send)
    (input : i.Valid) (w : waiting i = some j.val) (c : Counts i.layout i.mem)
    (same : ∀ q, held i q ∨ i.layout.actions.Contains q → t.read8 q = n.read8 q) :
    Posted i j k out m t := by
  have room := v.room
  have area := offset_within (off := 0) (n := 208) v.scratch.1 (by omega) (by decide)
  have fixed : Protected i.layout n t :=
    ⟨⟨area.1,fun q hit => same q (.inl (.inr (area.2 _ hit)))⟩,
     ⟨v.actions.1,fun q hit => same q (.inr hit)⟩,fun q hit _ _ => same q (.inl (.inl hit))⟩
  have answer := h.answer.keep v (t := t) ⟨v.state.1,fun q hit => same q (.inl (.inl hit))⟩
  exact ⟨h.wire,h.queue,h.unchanged.trans fixed.queue,answer,h.valid,fixed.core h.valid h.core,
    answer.node input w _ _,answer.counts c⟩

theorem Posted.deliver (h : Posted i j k out m n) (v : i.layout.Valid i.send)
    (c : Counts i.layout i.mem) (run : Round i.layout code j n t (forwarded i k out) 32) :
    Delivered i j k out code n t :=
  delivery v h.wire h.queue h.unchanged h.answer c run

end Discv5.OnWhoareyou
