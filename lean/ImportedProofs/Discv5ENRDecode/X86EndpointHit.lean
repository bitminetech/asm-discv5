import ImportedProofs.Discv5ENRDecode.X86EndpointPort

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

def EndpointBytes.update (prior : EndpointBytes) (slot : EndpointSlot) (value : Item) : EndpointBytes :=
  match slot.decode value with
  | none => prior
  | some bytes => prior.withSlot slot bytes

theorem ObservedEndpoints.hit (seen : ObservedEndpoints s m prior)
    (input : ∀ j, ∀ hj : j < wire.size,
      m.read (dataBase s off + BitVec.ofNat 64 j) = wire[j].toBitVec)
    (fit : value.offset + value.length ≤ wire.size)
    (eff : fieldEffect s off wire value m m' (action wire key value))
    (kind : value.kind = .bytes) (same : wireRowBytes wire key = slot.key) :
    ObservedEndpoints s m' (prior.update slot (.bytes (wireRowBytes wire value))) := by
  cases slot with
  | ipv4 =>
    simp only [action, kind, same, EndpointSlot.key, show KEY_IP ≠ KEY_ID by decide +kernel, ↓reduceIte] at eff
    simp only [EndpointBytes.update, EndpointSlot.decode, optionalAddress_bytes]
    by_cases ok : value.length = 4
    · rw [if_pos ok, fieldEffect] at eff
      rw [dif_pos ((bytes_len fit).trans ok), Option.map_some, eff]
      have result := seen.ipv4 input fit ok
      rw [row_bytes fit] at result
      exact result
    · rw [if_neg ok, fieldEffect] at eff
      rw [dif_neg (by rw [bytes_len fit]; exact ok), eff]
      exact seen
  | udp4 =>
    simp only [action, kind, same, EndpointSlot.key, show KEY_UDP ≠ KEY_ID by decide +kernel,
      show KEY_UDP ≠ KEY_IP by decide +kernel, ↓reduceIte] at eff
    simp only [EndpointBytes.update, EndpointSlot.decode, port_item fit]
    by_cases ok : canonicalPort wire value
    · rw [if_pos ok, fieldEffect] at eff
      obtain ⟨z, num, _, keep, eq, rfl⟩ := eff
      rw [if_pos ok, ← eq]
      exact (seen.same keep).port .udp4 (by decide) num
    · rw [if_neg ok, fieldEffect] at eff
      rw [if_neg ok, eff]
      exact seen
  | ipv6 =>
    simp only [action, kind, same, EndpointSlot.key, show KEY_IP6 ≠ KEY_ID by decide +kernel,
      show KEY_IP6 ≠ KEY_IP by decide +kernel,
      show KEY_IP6 ≠ KEY_UDP by decide +kernel, ↓reduceIte] at eff
    simp only [EndpointBytes.update, EndpointSlot.decode, optionalAddress_bytes]
    by_cases ok : value.length = 16
    · rw [if_pos ok, fieldEffect] at eff
      rw [dif_pos ((bytes_len fit).trans ok), Option.map_some, eff]
      have result := seen.ipv6 input fit ok
      rw [row_bytes fit] at result
      exact result
    · rw [if_neg ok, fieldEffect] at eff
      rw [dif_neg (by rw [bytes_len fit]; exact ok), eff]
      exact seen
  | udp6 =>
    simp only [action, kind, same, EndpointSlot.key, show KEY_UDP6 ≠ KEY_ID by decide +kernel,
      show KEY_UDP6 ≠ KEY_IP by decide +kernel,
      show KEY_UDP6 ≠ KEY_UDP by decide +kernel,
      show KEY_UDP6 ≠ KEY_IP6 by decide +kernel, ↓reduceIte] at eff
    simp only [EndpointBytes.update, EndpointSlot.decode, port_item fit]
    by_cases ok : canonicalPort wire value
    · rw [if_pos ok, fieldEffect] at eff
      obtain ⟨z, num, _, keep, eq, rfl⟩ := eff
      rw [if_pos ok, ← eq]
      exact (seen.same keep).port .udp6 (by decide) num
    · rw [if_neg ok, fieldEffect] at eff
      rw [if_neg ok, eff]
      exact seen

end Discv5.ENRDecode.X86_64
