import ImportedProofs.Discv5ENRDecode.X86EndpointModel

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

structure ObservedEndpoints (s : Cpu) (m : Mem) (expected : EndpointBytes) : Prop where
  field : ∀ slot : EndpointSlot, readOctets m (outputBase s + BitVec.ofNat 64 slot.offset) slot.width =
    (expected slot).getD (List.replicate slot.width 0)
  presence : outputRead s m 120 = expected.mask
  padding : readOctets m (outputBase s + BitVec.ofNat 64 84) 4 = List.replicate 4 0

theorem ObservedEndpoints.transfer (seen : ObservedEndpoints s m prior)
    (held : ∀ k width, 80 ≤ k → k + width ≤ 128 →
      Unchanged m m' (outputBase s + BitVec.ofNat 64 k) width) :
    ObservedEndpoints s m' prior := by
  constructor
  · intro tag
    rw [(held _ _ (by cases tag <;> decide) (by cases tag <;> decide)).octets, seen.field]
  · have word := (held 120 8 (by decide) (by decide)).word (j := 0) (by decide)
    rw [BitVec.add_zero] at word
    exact word.trans seen.presence
  · exact (held 84 4 (by decide) (by decide)).octets.trans seen.padding

theorem ObservedEndpoints.same (seen : ObservedEndpoints s m prior)
    (held : Unchanged m m' (outputBase s) 3208) : ObservedEndpoints s m' prior :=
  seen.transfer fun _ _ _ hi => held.subrange (by omega)

theorem Blank.endpoints (empty : Blank s m) : ObservedEndpoints s m (fun _ => none) := by
  constructor
  · intro tag
    exact empty.slice (by cases tag <;> decide) (by cases tag <;> decide)
  · have zero : ∀ n j, j + n ≤ 128 → 120 ≤ j →
        m.readN (outputBase s + BitVec.ofNat 64 j) n = 0 := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro j hi lo
        have next : outputBase s + BitVec.ofNat 64 j + 1 = outputBase s + BitVec.ofNat 64 (j+1) := by
          rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl
        rw [Mem.readN, next, ih (j+1) (by omega) (by omega), empty j (by omega) (by omega)]
        rfl
    exact zero 8 120 (by decide) (by decide)
  · exact empty.slice (by decide) (by decide)

end Discv5.ENRDecode.X86_64
