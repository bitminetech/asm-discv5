import ImportedProofs.Discv5OnHandshake.VerifyResult
import ImportedProofs.Discv5OnHandshake.Delivery
import ImportedProofs.Discv5OnHandshake.ProbeStable

namespace Discv5.OnHandshake

open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout Within offsets_apart offset_within disjoint_flip workPrefix)
open SendMessage.Layout (atOffset session_inside)
open PacketEncode (SameBytes)
open OnMessagePacket (Intact ScanFrame OpenKeep)
open AES128GHASH.RV64 (octets)

set_option maxHeartbeats 1200000

variable {l : Layout} {d : SendMessage.Input} {m n t : Memory} {i : Input}
  {j off : Nat} {src : Source} {code : Word}

/-- Includes the work context and the entire decoded header. -/
def packetPrefix (l : Layout) := atOffset l.scratch 0 1200

theorem prefix_inside (v : l.Valid d) : Within (packetPrefix l) l.scratch :=
  offset_within v.scratch.1 (by have := v.room; omega) (by decide)

structure Unchanged (l : Layout) (m n : Memory) : Prop where
  state : SameBytes m n l.stateArea
  queue : SameBytes m n l.actions
  packet : SameBytes m n (packetPrefix l)

structure BeforeOpen (l : Layout) (m n : Memory) : Prop extends Unchanged l m n where
  source : SameBytes m n (inbound l)
  clear : SameBytes m n l.plaintext

theorem Unchanged.trans (a : Unchanged l m n) (b : Unchanged l n t) : Unchanged l m t :=
  ⟨a.state.trans b.state,a.queue.trans b.queue,a.packet.trans b.packet⟩

theorem BeforeOpen.trans (a : BeforeOpen l m n) (b : BeforeOpen l n t) : BeforeOpen l m t :=
  ⟨a.toUnchanged.trans b.toUnchanged,a.source.trans b.source,a.clear.trans b.clear⟩

theorem Unchanged.slice (h : Unchanged l m n) {start len : Nat} (room : start + len ≤ 1200) :
    SameBytes m n (atOffset l.scratch start len) := by
  have sub := h.packet.slice (off := start) (len := len) room
  simpa only [packetPrefix,atOffset,BitVec.add_zero] using sub

theorem Unchanged.header (h : Unchanged l m n) : SameBytes m n (decodedHeader l) :=
  h.slice (start := 136) (len := 1064) (by decide)

theorem Unchanged.front (h : Unchanged l m n) : SameBytes m n (OnHandshake.front l) := by
  have sub := h.slice (start := 0) (len := 336) (by decide)
  simpa only [OnHandshake.front,atOffset,BitVec.add_zero] using sub

theorem Unchanged.cache (h : Unchanged l m n) (v : l.Valid d) (old : Cache l i m) :
    Cache l i n :=
  old.advance h.front (h.state.inside (session_inside v))

theorem Unchanged.reply (h : Unchanged l m n) (v : l.Valid d) (origin : l.origin = .reply)
    (before : Reply.Before m l d) : Reply.Before n l d := by
  have data : ReplyData l m n :=
    ⟨h.state.inside (local_inside v),h.slice (start := 0) (len := 208) (by decide),h.queue⟩
  exact data.rebuild v origin before d.sessions
    (sessions_kept v (h.state.inside (session_inside v)) before)

theorem Unchanged.embeddedAt (h : Unchanged l m n) (v : l.Valid d) (dec : Decoded i)
    (old : EmbeddedAt l i m) : EmbeddedAt l i n :=
  old.preserve v dec (h.slice (start := 336) (len := 324) (by decide)).2

theorem BeforeOpen.cipher (h : BeforeOpen l m n) (dec : Decoded i)
    (old : CipherInput l i off m) : CipherInput l i off n :=
  old.transfer dec h.header h.source (h.clear.first (by change 8 ≤ 1304; decide))

theorem intact_before (v : l.Valid d) (step : Intact l m n) : BeforeOpen l m n := by
  have w := step.scratch v
  have reg := decrypt_regions v
  exact ⟨⟨⟨v.state.1,fun _ x => step _ (.inr (.inr x))⟩,
    ⟨v.actions.1,fun _ x => step _ (.inr (.inl x))⟩,w.inside (prefix_inside v)⟩,
    w.inside reg.source,w.inside reg.destination⟩

theorem Unchanged.after_open (v : l.Valid d) (step : OpenKeep l m n) : Unchanged l m n := by
  obtain ⟨st,act,_⟩ := open_areas step v
  have sep : (packetPrefix l).Disjoint l.plaintext :=
    offsets_apart (off := 0) (n := 1200) (other := 5472) (size := 1304) v.scratch.1
      (by decide) (by have := v.room; omega) (by decide) (by decide)
  have sub := prefix_inside v
  exact ⟨st,act,sub.1,fun a x => step a (.inl (.inl (sub.2 _ x))) (fun y => sep a ⟨x,y⟩)⟩

end Discv5.OnHandshake
