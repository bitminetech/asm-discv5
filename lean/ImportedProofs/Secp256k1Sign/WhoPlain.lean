import ImportedProofs.Secp256k1Sign.WhoInclude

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

theorem ForMessage.keep (h : ForMessage i pt k sig m) (v : i.layout.Valid i.send)
    (input : i.Valid) (same : ∀ p, held i p → n.read8 p = m.read8 p) : ForMessage i pt k sig n := by
  have room := v.room
  have frame : Changes (held i) m n i.layout.plaintext.Contains := fun q seen _ => same q seen
  obtain ⟨state,update⟩ := h.state.scratch (off := 5472) (len := 1304) v
    (by decide) (by omega) (by decide) frame
  exact ⟨state,h.header.keep input update (by decide)⟩

theorem ForMessage.arguments (h : ForMessage i pt k sig m) (v : i.layout.Valid i.send)
    (input : i.Valid) (w : waiting i = some j) (msg : Plaintext i j n)
    (frame : Changes (held i) m n (messageWrites i))
    (same : ∀ p, held i p → t.read8 p = (initialise n i.layout.output.base 1304).read8 p) :
    SessionState i k t (afterNonce i) ∧ PacketEncode.Arguments t (encoder i j) (packet i j pt k sig) := by
  have room := v.room
  have area : Within i.layout.output i.layout.scratch :=
    offset_within (off := 6776) (n := 1304) v.scratch.1 (by omega) (by decide)
  have inside := SendMessage.header_inside area.1 (by change 24 ≤ 1304; decide)
  have setup := initialise_effect (m := n) (i := i) (cap := 1304) (a := i.layout.output.base)
    (fun q hit => .inr (area.2 _ (inside q hit)))
  have stable : SameBytes (initialise n i.layout.output.base 1304) t i.layout.output :=
    ⟨area.1,fun q hit => same q (.inr (area.2 q hit))⟩
  exact h.header.assemble h.state v input w msg frame
    ⟨stable.descriptor (by change 24 ≤ 1304; decide) setup.data,
      fun q hit off => (same q hit).trans (setup.frame q hit off)⟩

end Discv5.OnWhoareyou
