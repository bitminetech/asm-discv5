import ImportedProofs.Secp256k1Sign.WhoContext

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open SendMessage (Within Changes offset_within)
open SendMessage.Layout (atOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference

variable {i : Input} {j : Nat} {m n : Memory} {u : Vector UInt8 33}

theorem SignData.keep (h : SignData i j u m) (v : i.layout.Valid i.send) (w : waiting i = some j)
    (same : ∀ q, held i q → n.read8 q = m.read8 q) : SignData i j u n := by
  have a := loan v w
  have room := v.room
  have point : Within (pointArea i) i.layout.scratch :=
    offset_within (off := 13128) (n := 33) v.scratch.1 (by omega) (by decide)
  refine ⟨h.key.transfer ?_,h.challenge.transfer ?_,h.point.transfer ?_,h.peer.transfer ?_⟩
  · intro b hb
    have len : b < 32 := by simpa only [Vector.length_toList] using hb
    exact same _ (.inl (caller_region_contains_offset _ v.state.1 b
      (by change b < 245392; omega)))
  · intro b hb
    have len : b < 63 := by simpa only [Vector.length_toList] using hb
    exact same _ (.inr (a.salt.2 _ (caller_region_contains_offset _ a.salt.1 b len)))
  · intro b hb
    have len : b < 33 := by simpa only [Vector.length_toList] using hb
    exact same _ (.inr (point.2 _ (caller_region_contains_offset _ point.1 b len)))
  · intro b hb
    have len : b < 32 := by simpa only [Vector.length_toList] using hb
    exact same _ (.inl (a.remote.2 _ (caller_region_contains_offset _ a.remote.1 b len)))

theorem Consumed.keep (h : Consumed i m) (v : i.layout.Valid i.send)
    (same : ∀ q, held i q → n.read8 q = m.read8 q) : Consumed i n := by
  have room := v.room
  exact h.scratch v (off := 1296) (len := 64) (by decide) (by omega) (by decide)
    (fun q seen _ => same q seen)

def signatureArea (i : Input) := atOffset i.layout.scratch 1296 64

theorem sign_frame {stack : Region} (v : i.layout.Valid i.send) (sub : Within stack i.layout.stack)
    (frame : ∀ p, held i p → ¬stack.Contains p → ¬(signatureArea i).Contains p →
      n.read8 p = m.read8 p) : Changes (held i) m n (signatureArea i).Contains :=
  fun p seen => frame p seen (off_stack v sub seen)

end Discv5.OnWhoareyou
