import Proofs.Discv5LoadBE
import ImportedProofs.Discv5ENRDecode.RISCV64.EndpointPatch

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)
open Crypto.Reference (ByteList)

variable {wire : ByteArray} {rows : Array Record} {i n : Nat} {key value : Record} {s t : CPU}
  {m last : Memory} {flags count : Addr} {prev : Option Record} {result : Bool} {input : ByteList}

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside
  read32_of_cells entry_read64_cells read8_of_cell)
open Portable (PairOutputRows pairRowWords)

variable {size j k len width : Nat} {m' m'' : Memory} {pairs : List (ByteArray × Item)}

variable {prior : EndpointBytes} {slot : EndpointSlot} {item : Item}

def EndpointBytes.update (prior : EndpointBytes) (slot : EndpointSlot) (value : Item) : EndpointBytes :=
  match slot.decode value with
  | none => prior
  | some bytes => prior.withSlot slot bytes

theorem port_fits (ok : canonicalPort input.bytes value) : portNumber input value < 2^64 := by
  have below := Discv5.LoadBE.reference_lt (rowBytes input.bytes value)
  rw [show (rowBytes input.bytes value).length = value.length by simp [rowBytes]] at below
  exact Nat.lt_of_lt_of_le below ((Nat.pow_le_pow_right (by decide) ok.1).trans (by decide))

theorem ObservedEndpoints.hit (seen : ObservedEndpoints s m prior) (b : Buffers s input size)
    (bytes : ∀ j, j < input.bytes.size → m.read8 (wireAddr s input j) = input.bytes.data[j]!.toBitVec)
    (fit : value.offset + value.length ≤ input.bytes.size)
    (kind : value.kind = .bytes) (same : wireRowBytes input.bytes key = slot.key) :
    ObservedEndpoints s (actionMemory s input value m (action input key value))
      (prior.update slot (.bytes (wireRowBytes input.bytes value))) := by
  cases slot with
  | ipv4 =>
    simp only [action, byteAction, kind, same, EndpointSlot.key,
      show KEY_IP ≠ KEY_ID by decide +kernel, ↓reduceIte,
      EndpointBytes.update, EndpointSlot.decode, optionalAddress_bytes]
    by_cases ok : value.length = 4
    · rw [if_pos ok, dif_pos ((bytes_len fit).trans ok), Option.map_some]
      have published := seen.address b .ipv4 ok fit bytes
      rw [row_bytes fit] at published
      exact published
    · rw [if_neg ok, dif_neg (by rw [bytes_len fit]; exact ok)]
      exact seen
  | udp4 =>
    simp only [action, byteAction, kind, same, EndpointSlot.key,
      show KEY_UDP ≠ KEY_ID by decide +kernel,
      show KEY_UDP ≠ KEY_IP by decide +kernel, ↓reduceIte,
      EndpointBytes.update, EndpointSlot.decode, port_item fit]
    by_cases ok : canonicalPort input.bytes value
    · rw [if_pos ok, if_pos ok]
      have result := seen.port b .udp4 (by decide) (BitVec.ofNat 64 (portNumber input value))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (port_fits ok)] at result
      exact result
    · rw [if_neg ok, if_neg ok]
      exact seen
  | ipv6 =>
    simp only [action, byteAction, kind, same, EndpointSlot.key,
      show KEY_IP6 ≠ KEY_ID by decide +kernel,
      show KEY_IP6 ≠ KEY_IP by decide +kernel,
      show KEY_IP6 ≠ KEY_UDP by decide +kernel, ↓reduceIte,
      EndpointBytes.update, EndpointSlot.decode, optionalAddress_bytes]
    by_cases ok : value.length = 16
    · rw [if_pos ok, dif_pos ((bytes_len fit).trans ok), Option.map_some]
      have published := seen.address b .ipv6 ok fit bytes
      rw [row_bytes fit] at published
      exact published
    · rw [if_neg ok, dif_neg (by rw [bytes_len fit]; exact ok)]
      exact seen
  | udp6 =>
    simp only [action, byteAction, kind, same, EndpointSlot.key,
      show KEY_UDP6 ≠ KEY_ID by decide +kernel,
      show KEY_UDP6 ≠ KEY_IP by decide +kernel,
      show KEY_UDP6 ≠ KEY_UDP by decide +kernel,
      show KEY_UDP6 ≠ KEY_IP6 by decide +kernel, ↓reduceIte,
      EndpointBytes.update, EndpointSlot.decode, port_item fit]
    by_cases ok : canonicalPort input.bytes value
    · rw [if_pos ok, if_pos ok]
      have result := seen.port b .udp6 (by decide) (BitVec.ofNat 64 (portNumber input value))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (port_fits ok)] at result
      exact result
    · rw [if_neg ok, if_neg ok]
      exact seen

theorem ObservedEndpoints.miss (seen : ObservedEndpoints s m prior) (b : Buffers s input size)
    (other : ∀ slot : EndpointSlot, wireRowBytes input.bytes key ≠ slot.key) :
    ObservedEndpoints s (actionMemory s input value m (action input key value)) prior := by
  have kind : action input key value = .ignore ∨ action input key value = .identity ∨
      action input key value = .reject ∨ action input key value = .secp := by
    simp only [action, byteAction,
      show wireRowBytes input.bytes key ≠ KEY_IP from other .ipv4,
      show wireRowBytes input.bytes key ≠ KEY_UDP from other .udp4,
      show wireRowBytes input.bytes key ≠ KEY_IP6 from other .ipv6,
      show wireRowBytes input.bytes key ≠ KEY_UDP6 from other .udp6, ↓reduceIte]
    split_ifs <;> decide
  rcases kind with h | h | h | h <;> rw [h]
  · exact seen
  · exact seen
  · exact seen
  · exact seen.transfer (b.hold_move (k := 32) (width := 33) (by decide) (by decide) (by decide) _ _)

end Discv5.ENRDecode.RISCV64
