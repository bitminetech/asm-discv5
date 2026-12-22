import ImportedProofs.Secp256k1Sign.WhoAssembled
import ImportedProofs.Secp256k1Sign.WhoFlagged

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

variable {i : Input} {j : Nat} {m n t : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray} {x y : Address}

variable {stack : Region} {pre post : Memory} {physical : Address → Address}

structure ReadyIV (i : Input) (pt : Vector UInt8 33) (k : SessionKeys) (sig : ByteArray)
    (m : Memory) : Prop where
  state : SessionState i k m (afterKey i)
  header : HeaderBase i pt sig m

structure ReadyCounter (i : Input) (pt : Vector UInt8 33) (k : SessionKeys) (sig : ByteArray)
    (m : Memory) : Prop where
  state : SessionState i k m (afterIV i)
  header : Identified i pt sig m

structure ReadySuffix (i : Input) (pt : Vector UInt8 33) (k : SessionKeys) (sig : ByteArray)
    (m : Memory) : Prop where
  state : SessionState i k m (afterIV i)
  header : Identified i pt sig m
  counter : CounterBytes i m

structure ReadyAttach (i : Input) (pt : Vector UInt8 33) (k : SessionKeys) (sig : ByteArray)
    (m : Memory) : Prop where
  state : SessionState i k m (afterNonce i)
  header : Nonced i pt sig m

theorem Offer.begin_iv (h : Offer i j pt k sig m) (v : i.layout.Valid i.send)
    (valid : i.Valid) (run : Stored i k m n)
    (same : ∀ q, held i q → t.read8 q = (OnWhoareyou.flagged i n).read8 q) : ReadyIV i pt k sig t := by
  obtain ⟨state,head⟩ := h.flagged v valid run same
  exact ⟨state,head⟩

theorem ReadyIV.sender (h : ReadyIV i pt k sig m) (v : i.layout.Valid i.send) (valid : i.Valid)
    (sub : Within stack i.layout.stack) (eff : Sample.iv.Effect i (held i) stack m n)
    (copy : Copied physical pre.read8 post.read8 i.layout.outgoingId.base i.layout.sourceId.base 32)
    (unique : ∀ a, held i a → ∀ b, i.layout.outgoingId.Contains b → physical a = physical b → a = b)
    (before : ∀ p, held i p → pre.read8 p = n.read8 p)
    (after : ∀ p, held i p → t.read8 p = post.read8 p) : ReadyCounter i pt k sig t := by
  have room := v.room
  have src : Within i.layout.sourceId i.layout.stateArea :=
    offset_within (off := 72) (n := 32) v.state.1 (by change 72+32 ≤ 245392; decide) (by decide)
  have dst : Within i.layout.outgoingId i.layout.scratch :=
    offset_within (off := 1240) (n := 32) v.scratch.1 (by omega) (by decide)
  have call : Move i pre post i.layout.outgoingId i.layout.sourceId.base := copy.move dst.1 unique
  have last := call.exit dst after
  have move : Move i n t i.layout.outgoingId i.layout.sourceId.base := by
    refine ⟨?_,fun q seen away => (last.rest q seen away).trans (before q seen)⟩
    intro b hb
    exact (last.bytes b hb).trans (before _ (.inl (src.2 _ (caller_region_contains_offset _ src.1 b hb))))
  obtain ⟨state,masked⟩ := h.header.draw h.state v sub eff
  obtain ⟨next,identified⟩ := masked.identify state v valid move
  exact ⟨next,identified⟩

theorem ReadyCounter.store (h : ReadyCounter i pt k sig m) (v : i.layout.Valid i.send)
    (bytes : CounterBytes i n) (writes : Changes (held i) m n (atOffset i.layout.scratch 1216 4).Contains)
    (same : ∀ p, held i p → t.read8 p = n.read8 p) : ReadySuffix i pt k sig t := by
  have room := v.room
  have area := offset_within (off := 1216) (n := 4) v.scratch.1 (by omega) (by decide)
  have kept : Changes (held i) m t (atOffset i.layout.scratch 1216 4).Contains :=
    fun q seen away => (same q seen).trans (writes q seen away)
  obtain ⟨next,u⟩ := h.state.scratch (off := 1216) (len := 4) v (by decide) (by omega) (by decide) kept
  refine ⟨next,h.header.keep u (by decide),?_⟩
  intro b hb
  exact (same _ (.inr (area.2 _ (caller_region_contains_offset _ area.1 b hb)))).trans (bytes b hb)

theorem ReadySuffix.finish (h : ReadySuffix i pt k sig m) (v : i.layout.Valid i.send)
    (sub : Within stack i.layout.stack) (eff : Sample.suffix.Effect i (held i) stack m n) :
    ReadyAttach i pt k sig n := by
  obtain ⟨next,u⟩ := h.state.draw v sub eff
  exact ⟨next,h.header.keep u (by decide),(nonce_bytes v sub h.counter eff).1⟩

theorem ReadyAttach.keep (h : ReadyAttach i pt k sig m) (v : i.layout.Valid i.send)
    (same : ∀ q, held i q → n.read8 q = m.read8 q) : ReadyAttach i pt k sig n := by
  have room := v.room
  have frame : Changes (held i) m n (atOffset i.layout.scratch 1400 24).Contains :=
    fun q seen _ => same q seen
  obtain ⟨state,update⟩ := h.state.scratch (off := 1400) (len := 24) v (by decide) (by omega)
    (by decide) frame
  exact ⟨state,h.header.keep update (by decide)⟩

end Discv5.OnWhoareyou
