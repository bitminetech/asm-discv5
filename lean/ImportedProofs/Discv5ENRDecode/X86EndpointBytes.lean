import ImportedProofs.Discv5ENRDecode.X86EndpointScan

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

def endpointBytes (c : CheckedRecord) :=
  addressField 8 c.ipv4 ++ littleEndian 8 (c.udp4.map UInt16.toNat |>.getD 0) ++
    addressField 16 c.ipv6 ++ littleEndian 8 (c.udp6.map UInt16.toNat |>.getD 0) ++ littleEndian 8 c.presence

theorem ObservedEndpoints.octets {c : CheckedRecord} (seen : ObservedEndpoints s m (checkedEndpointBytes c)) :
    readOctets m (outputBase s + BitVec.ofNat 64 80) 48 = endpointBytes c := by
  have ip4 : readOctets m (outputBase s + BitVec.ofNat 64 80) 4 ++ List.replicate 4 0 =
      addressField 8 c.ipv4 := by
    rw [show readOctets m (outputBase s + BitVec.ofNat 64 80) 4 = _ from seen.field .ipv4]
    cases eq : c.ipv4 <;> simp [checkedEndpointBytes, eq, addressField, EndpointSlot.width]
  have ip6 : readOctets m (outputBase s + BitVec.ofNat 64 96) 16 = addressField 16 c.ipv6 := by
    rw [show readOctets m (outputBase s + BitVec.ofNat 64 96) 16 = _ from seen.field .ipv6]
    cases eq : c.ipv6 <;> simp [checkedEndpointBytes, eq, addressField, EndpointSlot.width]
  have udp4 : readOctets m (outputBase s + BitVec.ofNat 64 88) 8 =
      littleEndian 8 (c.udp4.map UInt16.toNat |>.getD 0) := by
    rw [show readOctets m (outputBase s + BitVec.ofNat 64 88) 8 = _ from seen.field .udp4]
    cases eq : c.udp4 <;> simp [checkedEndpointBytes, eq]
    decide
  have udp6 : readOctets m (outputBase s + BitVec.ofNat 64 112) 8 =
      littleEndian 8 (c.udp6.map UInt16.toNat |>.getD 0) := by
    rw [show readOctets m (outputBase s + BitVec.ofNat 64 112) 8 = _ from seen.field .udp6]
    cases eq : c.udp6 <;> simp [checkedEndpointBytes, eq]
    decide
  have small : c.presence < 2^64 := by
    unfold CheckedRecord.presence
    generalize c.ipv4.isSome = x
    generalize c.ipv6.isSome = y
    generalize c.udp4.isSome = z
    generalize c.udp6.isSome = w
    cases x <;> cases y <;> cases z <;> cases w <;> decide
  change readOctets _ _ (4 + 4 + 8 + 16 + 8 + 8) = _
  rw [readOctets_append, readOctets_append, readOctets_append, readOctets_append, readOctets_append]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  change readOctets _ (outputBase s + BitVec.ofNat 64 80) 4 ++
    readOctets _ (outputBase s + BitVec.ofNat 64 84) 4 ++
    readOctets _ (outputBase s + BitVec.ofNat 64 88) 8 ++
    readOctets _ (outputBase s + BitVec.ofNat 64 96) 16 ++
    readOctets _ (outputBase s + BitVec.ofNat 64 112) 8 ++
    readOctets _ (outputBase s + BitVec.ofNat 64 120) 8 = _
  rw [seen.padding, ip4, udp4, ip6, udp6, output_word, seen.presence,
    checkedEndpointMask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rfl

end Discv5.ENRDecode.X86_64
