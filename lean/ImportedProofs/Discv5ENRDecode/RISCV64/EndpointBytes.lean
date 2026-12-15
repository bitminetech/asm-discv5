import ImportedProofs.Discv5ENRDecode.RISCV64.LittleEndian

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
open AES128GHASH.RV64 (octets)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (Item)
variable {s u v t a : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {record : Enr} {key : ByteArray} {bytes : List UInt8} {m m' last : Memory} {spans : List PairSpan}
  {n j i k len width : Nat} {pairs : List (ByteArray × Item)}

def endpointBytes (c : CheckedRecord) :=
  addressField 8 c.ipv4 ++ littleEndian 8 (c.udp4.map UInt16.toNat |>.getD 0) ++
    addressField 16 c.ipv6 ++ littleEndian 8 (c.udp6.map UInt16.toNat |>.getD 0) ++ littleEndian 8 c.presence

theorem ObservedEndpoints.published {c : CheckedRecord} (seen : ObservedEndpoints s m (checkedEndpointBytes c)) :
    octets m (s.reg 12 + BitVec.ofNat 64 80) 48 = endpointBytes c := by
  have ip4 : octets m (s.reg 12 + BitVec.ofNat 64 80) 4 ++ List.replicate 4 0 =
      addressField 8 c.ipv4 := by
    rw [show octets m (s.reg 12 + BitVec.ofNat 64 80) 4 = _ from seen.field .ipv4]
    cases eq : c.ipv4 <;> simp [checkedEndpointBytes, eq, addressField, EndpointSlot.width]
  have ip6 : octets m (s.reg 12 + BitVec.ofNat 64 96) 16 = addressField 16 c.ipv6 := by
    rw [show octets m (s.reg 12 + BitVec.ofNat 64 96) 16 = _ from seen.field .ipv6]
    cases eq : c.ipv6 <;> simp [checkedEndpointBytes, eq, addressField, EndpointSlot.width]
  have udp4 : octets m (s.reg 12 + BitVec.ofNat 64 88) 8 =
      littleEndian 8 (c.udp4.map UInt16.toNat |>.getD 0) := by
    rw [show octets m (s.reg 12 + BitVec.ofNat 64 88) 8 = _ from seen.field .udp4]
    cases eq : c.udp4 <;> simp [checkedEndpointBytes, eq]
    decide
  have udp6 : octets m (s.reg 12 + BitVec.ofNat 64 112) 8 =
      littleEndian 8 (c.udp6.map UInt16.toNat |>.getD 0) := by
    rw [show octets m (s.reg 12 + BitVec.ofNat 64 112) 8 = _ from seen.field .udp6]
    cases eq : c.udp6 <;> simp [checkedEndpointBytes, eq]
    decide
  have small : c.presence < 2^64 := by
    unfold CheckedRecord.presence
    generalize c.ipv4.isSome = x
    generalize c.ipv6.isSome = y
    generalize c.udp4.isSome = z
    generalize c.udp6.isSome = w
    cases x <;> cases y <;> cases z <;> cases w <;> decide
  change octets _ _ (4 + 4 + 8 + 16 + 8 + 8) = _
  rw [Point.octets_append, Point.octets_append, Point.octets_append, Point.octets_append, Point.octets_append]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  change octets _ (s.reg 12 + BitVec.ofNat 64 80) 4 ++
    octets _ (s.reg 12 + BitVec.ofNat 64 84) 4 ++
    octets _ (s.reg 12 + BitVec.ofNat 64 88) 8 ++
    octets _ (s.reg 12 + BitVec.ofNat 64 96) 16 ++
    octets _ (s.reg 12 + BitVec.ofNat 64 112) 8 ++
    octets _ (s.reg 12 + BitVec.ofNat 64 120) 8 = _
  have pad : octets m (s.reg 12 + BitVec.ofNat 64 84) 4 = List.replicate 4 0 := seen.padding
  rw [pad, ip4, udp4, ip6, udp6, octets64, show m.read64 (s.reg 12 + BitVec.ofNat 64 120) = _ from seen.presence,
    checkedEndpointMask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rfl

end Discv5.ENRDecode.RISCV64
