import ImportedProofs.Secp256k1Sign.WhoFlag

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

def flagged (i : Input) (m : Memory) :=
  (withCounter i m).write64 (i.layout.header.base + 32) 2

theorem Offer.flagged (h : Offer i j pt k sig m) (v : i.layout.Valid i.send)
    (valid : i.Valid) (run : Stored i k m n)
    (same : ∀ q, held i q → t.read8 q = (OnWhoareyou.flagged i n).read8 q) :
    SessionState i k t (afterKey i) ∧ HeaderBase i pt sig t := by
  have room := v.room
  have flag := offset_within (off := 1232) (n := 8) v.scratch.1 (by omega) (by decide)
  apply h.flag v valid run
  constructor
  · apply Eq.trans _ (Discv5.Bucket.ARM64.read64_write64 (withCounter i n) (i.layout.header.base + 32) 2)
    apply PacketEncode.read64_agrees
    intro b hb
    apply same
    rw [flag_base]
    exact .inr (flag.2 _ (caller_region_contains_offset _ flag.1 b hb))
  · intro q seen off
    rw [same q seen]
    unfold OnWhoareyou.flagged
    apply Crypto.ARM64.Imported.read8_write64_outside_ne
    exact fun b eq => off ⟨b.val,b.isLt,eq⟩

end Discv5.OnWhoareyou
