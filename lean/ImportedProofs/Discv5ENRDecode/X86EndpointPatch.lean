import ImportedProofs.Discv5ENRDecode.X86EndpointView

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Bucket.X86_64 (offset_in read_written_byte read_write_word)
open Discv5.Copy.X86_64 (readBytes)
open Portable (PairOutputRows pairRowWords SpanWords rowValueFields truncateWord)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (Item)

variable {m m' last : Mem} {j k width : Nat} {ptr : Val} {pairs : List (ByteArray × Item)}

variable {base : Val} {layout : LinkLayout} {a : Authority} {mask : Val}

variable {record : Enr} {point : ByteArray} {bytes : List UInt8}

open EthLib.Networking.Enr (keyLt)

variable {prior : EndpointBytes} {slot : EndpointSlot} {item : Item}

theorem ObservedEndpoints.patch (seen : ObservedEndpoints s m prior)
    (held : ∀ k width, 80 ≤ k → k + width ≤ 128 →
      (k + width ≤ slot.offset ∨ slot.offset + slot.width ≤ k) →
      Unchanged m m' (outputBase s + BitVec.ofNat 64 k) width)
    (written : readOctets m' (outputBase s + BitVec.ofNat 64 slot.offset) slot.width = bytes) :
    ObservedEndpoints s (flagWrite s m' slot.presence) (prior.withSlot slot bytes) := by
  have flag (k width : Nat) (hi : k + width ≤ 120) :
      Unchanged m' (flagWrite s m' slot.presence) (outputBase s + BitVec.ofNat 64 k) width :=
    word_range _ _ _ _ (by decide) (by omega) (Or.inl hi)
  constructor
  · intro tag
    have bound : tag.offset + tag.width ≤ 120 := by cases tag <;> decide
    rw [(flag _ _ bound).octets]
    by_cases same : tag = slot
    · subst tag
      simpa [EndpointBytes.withSlot] using written
    · have separate : tag.offset + tag.width ≤ slot.offset ∨ slot.offset + slot.width ≤ tag.offset := by
        cases tag <;> cases slot <;> first | exact (same rfl).elim | decide
      rw [(held _ _ (by cases tag <;> decide) (by omega) separate).octets, seen.field]
      simp [EndpointBytes.withSlot, same]
  · have prevWord := (held 120 8 (by decide) (by decide) (by cases slot <;> decide)).word
      (j := 0) (by decide)
    rw [BitVec.add_zero] at prevWord
    have eq : outputRead s m' 120 = prior.mask := prevWord.trans seen.presence
    rw [EndpointBytes.withSlot_mask, flagWrite, eq]
    exact read_write_word _ _ _
  · rw [(flag _ _ (by decide)).octets,
      (held 84 4 (by decide) (by decide) (by cases slot <;> decide)).octets, seen.padding]

end Discv5.ENRDecode.X86_64
