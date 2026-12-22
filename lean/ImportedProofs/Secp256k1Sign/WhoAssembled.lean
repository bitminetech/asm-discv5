import ImportedProofs.Secp256k1Sign.WhoRecord
import ImportedProofs.Secp256k1Sign.WhoEncoded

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

theorem SessionState.destination (h : SessionState i k m x)
    (v : i.layout.Valid i.send) (input : i.Valid) (w : waiting i = some j) :
    Bytes m (request i j) i.send.peer.toList := by
  have src := h.message v input w
  exact src.slot.initial_bytes (by rw [Vector.length_toList]; change 32 ≤ 152; decide)
    (input.peer j w).peer

/-- RequestMessage writes the plaintext and the temporary payload at 11016.
    The header fits entirely below both regions. -/
def messageWrites (i : Input) (q : Address) : Prop :=
  (atOffset i.layout.scratch 11016 37).Contains q ∨ i.layout.plaintext.Contains q

theorem message_window (v : i.layout.Valid i.send) {q : Address} (hit : messageWrites i q) :
    (atOffset i.layout.scratch 5472 5581).Contains q := by
  have room := v.room
  have a := SendMessage.offset_nat (off := 5472) (n := 5581) v.scratch.1 (by omega) (by decide)
  have b := SendMessage.offset_nat (off := 11016) (n := 37) v.scratch.1 (by omega) (by decide)
  change i.layout.plaintext.base.toNat = _ at a
  rcases hit with tmp|out
  · change i.layout.plaintext.base.toNat ≤ q.toNat ∧ q.toNat < i.layout.plaintext.base.toNat + 5581
    unfold Region.Contains at tmp
    have size : (atOffset i.layout.scratch 11016 37).bytes = 37 := rfl
    omega
  · exact ⟨out.1,lt_of_lt_of_le out.2 (Nat.add_le_add_left (by change 1304 ≤ 5581; decide) _)⟩

theorem HandshakeHeader.assemble (h : HandshakeHeader i pt sig m)
    (s : SessionState i k m (afterNonce i))
    (v : i.layout.Valid i.send) (input : i.Valid) (w : waiting i = some j)
    (msg : Plaintext i j n) (writes : Changes (held i) m n (messageWrites i))
    (output : SendMessage.HeaderEffect (held i) n t i.layout.output.base 1304 0) :
    SessionState i k t (afterNonce i) ∧
    PacketEncode.Arguments t (encoder i j) (packet i j pt k sig) := by
  have room := v.room
  obtain ⟨mid,a⟩ := s.scratch (off := 5472) (len := 5581) v (by decide) (by omega) (by decide)
    (writes.widen (fun _ hit => message_window v hit))
  have dst : Within i.layout.output i.layout.scratch :=
    offset_within (off := 6776) (n := 1304) v.scratch.1 (by omega) (by decide)
  have frame := output.frame.widen (SendMessage.header_inside dst.1 (by change 24 ≤ 1304; decide))
  obtain ⟨last,b⟩ := mid.scratch (off := 6776) (len := 1304) v (by decide) (by omega) (by decide) frame
  have header := (h.keep input a (by decide)).keep input b (by decide)
  have stable : SameBytes n t i.layout.plaintext :=
    b.outside (other := 5472) (size := 1304) (by omega) (by decide) (by decide)
  refine ⟨last,header.arguments last.installed (last.destination v input w)
    (stable.list ?_ (Nat.le_refl 1304) msg) output.data.size⟩
  have small := payload_size input w
  simp [Crypto.Reference.ByteList.WellFormed]
  omega

end Discv5.OnWhoareyou
