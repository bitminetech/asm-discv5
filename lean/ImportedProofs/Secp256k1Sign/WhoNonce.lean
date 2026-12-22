import ImportedProofs.Secp256k1Sign.WhoInstalled
import Proofs.Discv5StoreBEEthLib

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open SendMessage (Within offset_within offsets_apart Changes)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open PacketEncode (Bytes SameBytes)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

variable {i : Input} {m n t : Memory} {k : SessionKeys} {stack : Region}

def CounterBytes (i : Input) (m : Memory) :=
  ∀ b < 4, m.read8 (i.layout.nonce.base + BitVec.ofNat 64 b) = StoreBE.byteAt 1 (4-1-b)

theorem CounterBytes.bytes (h : CounterBytes i m) :
    Bytes m i.layout.nonce.base (EthLib.Base.ByteOrder.toBE 4 1).toList := by
  intro b hb
  have lt : b < 4 := by simpa only [Vector.length_toList] using hb
  have eq := congrArg (fun xs => xs[b]?) (StoreBE.ethlibEncode_eq_encode 1 4)
  dsimp only at eq
  rw [List.getElem?_eq_getElem (by simpa using lt),List.getElem?_eq_getElem (by simpa using lt),
    StoreBE.encode_get 1 4 b lt] at eq
  have enc := Option.some.inj eq
  simp only [StoreBE.ethlibEncode,List.getElem_map] at enc
  exact (h b lt).trans enc.symm

theorem nonce_bytes (v : i.layout.Valid i.send) (sub : Within stack i.layout.stack)
    (head : CounterBytes i m) (tail : Sample.suffix.Effect i (held i) stack m n) :
    Bytes n i.layout.nonce.base (nonce i).toList ∧ n.read64 i.layout.cursor.base = afterNonce i := by
  have room := v.room
  have part := offset_within (off := 1216) (n := 4) v.scratch.1 (by omega) (by decide)
  have front : Bytes n i.layout.nonce.base (EthLib.Base.ByteOrder.toBE 4 1).toList := by
    apply head.bytes.transfer
    intro b hb
    have lt : b < 4 := by simpa only [Vector.length_toList] using hb
    have hit := caller_region_contains_offset _ part.1 b lt
    have seen := part.2 _ hit
    apply tail.frame _ (.inr seen)
    rintro (onStack|counter|suffix)
    · exact off_stack v sub (.inr seen) onStack
    · exact v.stateScratch _ ⟨(SendMessage.Layout.cursor_inside v).2 _ counter,seen⟩
    · exact offsets_apart (off := 1216) (n := 4) (other := 1220) (size := 8)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,suffix⟩
  refine ⟨?_,tail.suffix_bytes.2⟩
  rw [nonce,Vector.toList_append]
  apply front.append
  rw [Vector.length_toList]
  change Bytes n (i.layout.scratch.base + 1216#64 + 4#64) _
  rw [BitVec.add_assoc]
  exact tail.suffix_bytes.1

/-- The signature and public point occupy the handshake header, below the
session-key material that SessionPut will consume. -/
theorem KeyBytes.through_header (v : i.layout.Valid i.send)
    (keys : KeyBytes i k m)
    (written : Changes (held i) m n i.layout.header.Contains) :
    KeyBytes i k n := by
  have room := v.room
  have keep (off : Nat) (lo : 13064 ≤ off) (hi : off ≤ 13080) (b : Nat) (hb : b < 16) :
      field n (i.layout.scratch.base + BitVec.ofNat 64 off) b =
        field m (i.layout.scratch.base + BitVec.ofNat 64 off) b := by
    have sub := offset_within (off := off) (n := 16) v.scratch.1 (by omega) (by decide)
    have hit := caller_region_contains_offset _ sub.1 b hb
    exact written _ (.inr (sub.2 _ hit)) (fun bad =>
      offsets_apart (off := 1200) (n := 1064) (other := off) (size := 16)
        v.scratch.1 (by omega) (by omega) (by decide) (by decide) _ ⟨bad,hit⟩)
  exact ⟨fun b h => (keep 13064 (by decide) (by decide) b h).trans (keys.write b h),
    fun b h => (keep 13080 (by decide) (by decide) b h).trans (keys.read b h)⟩

end Discv5.OnWhoareyou
