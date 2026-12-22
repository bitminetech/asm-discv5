import ImportedProofs.Secp256k1Sign.WhoFlag
import ImportedProofs.Secp256k1Sign.WhoNonce
import ImportedProofs.Secp256k1Sign.WhoAttachment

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

variable {stack : Region} {off len : Nat}

structure Masked (i : Input) (pt : Vector UInt8 33) (sig : ByteArray) (m : Memory)
    : Prop extends HeaderBase i pt sig m where
  iv : Bytes m i.layout.iv.base (SendMessage.draw i.send (afterKey i) 16).toList

structure Identified (i : Input) (pt : Vector UInt8 33) (sig : ByteArray) (m : Memory)
    : Prop extends Masked i pt sig m where
  source : Bytes m i.layout.outgoingId.base i.send.localId.toList

structure Nonced (i : Input) (pt : Vector UInt8 33) (sig : ByteArray) (m : Memory)
    : Prop extends Identified i pt sig m where
  suffix : Bytes m i.layout.nonce.base (nonce i).toList

theorem HeaderBase.draw (h : HeaderBase i pt sig m) (s : SessionState i k m (afterKey i))
    (v : i.layout.Valid i.send) (sub : Within stack i.layout.stack)
    (eff : Sample.iv.Effect i (held i) stack m n) :
    SessionState i k n (afterIV i) ∧ Masked i pt sig n := by
  obtain ⟨next,u⟩ := s.draw v sub eff
  exact ⟨next,h.keep u (by decide) (by decide),eff.iv_bytes.1⟩

theorem Masked.keep (h : Masked i pt sig m) (u : Update i m n off len)
    (lo : 1216 ≤ off) (flag : off + len ≤ 1232 ∨ 1240 ≤ off)
    (auth : off + len ≤ 1296 ∨ 1393 ≤ off) : Masked i pt sig n := by
  have room := u.valid.room
  have iv := u.outside (other := 1200) (size := 16) (by omega) (by decide) (.inr lo)
  exact ⟨h.toHeaderBase.keep u flag auth,
    iv.initial_bytes (by rw [Vector.length_toList]; exact Nat.le_refl 16) h.iv⟩

theorem Masked.identify (h : Masked i pt sig m) (s : SessionState i k m (afterIV i))
    (v : i.layout.Valid i.send) (valid : i.Valid)
    (copy : Move i m n i.layout.outgoingId i.layout.sourceId.base) :
    SessionState i k n (afterIV i) ∧ Identified i pt sig n := by
  have room := v.room
  obtain ⟨next,u⟩ := s.scratch (off := 1240) (len := 32) v (by decide) (by omega) (by decide) copy.rest
  refine ⟨next,h.keep u (by decide) (by decide) (by decide),?_⟩
  intro b hb
  exact (copy.bytes b (by change b < 32; simpa only [Vector.length_toList] using hb)).trans
    (s.source v valid b hb)

theorem Identified.keep (h : Identified i pt sig m) (u : Update i m n off len)
    (span : 1216 ≤ off ∧ off + len ≤ 1232 ∨ 1393 ≤ off) : Identified i pt sig n := by
  have room := u.valid.room
  have src := u.outside (other := 1240) (size := 32) (by omega) (by decide) (by omega)
  exact ⟨h.toMasked.keep u (by omega) (by omega) (by omega),
    src.initial_bytes (by rw [Vector.length_toList]; exact Nat.le_refl 32) h.source⟩

theorem Identified.counter (h : Identified i pt sig m) (s : SessionState i k m (afterIV i))
    (v : i.layout.Valid i.send) (bytes : CounterBytes i n)
    (frame : Changes (held i) m n (atOffset i.layout.scratch 1216 4).Contains)
    (sub : Within stack i.layout.stack) (eff : Sample.suffix.Effect i (held i) stack n t) :
    SessionState i k t (afterNonce i) ∧ Nonced i pt sig t := by
  have room := v.room
  obtain ⟨mid,u⟩ := s.scratch (off := 1216) (len := 4) v (by decide) (by omega) (by decide) frame
  obtain ⟨next,w⟩ := mid.draw v sub eff
  exact ⟨next,(h.keep u (by decide)).keep w (by decide),(nonce_bytes v sub bytes eff).1⟩

theorem Nonced.keep (h : Nonced i pt sig m) (u : Update i m n off len)
    (lo : 1393 ≤ off) : Nonced i pt sig n := by
  have room := u.valid.room
  have area := u.outside (other := 1216) (size := 12) (by omega) (by decide) (by omega)
  exact ⟨h.toIdentified.keep u (.inr lo),
    area.initial_bytes (by rw [Vector.length_toList]; exact Nat.le_refl 12) h.suffix⟩

theorem Nonced.complete (h : Nonced i pt sig m) (a : Attachment i m) :
    HandshakeHeader i pt sig m :=
  ⟨h.flag,h.iv,h.suffix,h.source,h.signature,h.point,a.desc,a.data⟩

end Discv5.OnWhoareyou
