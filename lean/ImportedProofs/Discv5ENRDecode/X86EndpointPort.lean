import Proofs.Discv5LoadBE
import ImportedProofs.Discv5ENRDecode.X86EndpointWrite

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

theorem port_item (fit : value.offset + value.length ≤ wire.size) :
    (optionalPortItem (.bytes (wireRowBytes wire value))).map (fun port => littleEndian 8 port.toNat) =
    if canonicalPort wire value then some (littleEndian 8 (Discv5.LoadBE.reference (rowBytes wire value)))
    else none := by
  have head : (wireRowBytes wire value).data.toList.head? ≠ some 0 ↔ leadingValid wire value := by
    rw [← row_bytes fit, rowBytes, List.head?_eq_getElem?, List.getElem?_map]
    by_cases empty : value.length = 0
    · simp [leadingValid, empty]
    · rw [List.getElem?_eq_getElem (by simp only [List.length_range]; omega), List.getElem_range]
      simp [leadingValid, empty]
  rw [optionalPort_bytes, bytes_len fit]
  by_cases ok : canonicalPort wire value
  · rw [if_pos ok, if_pos ⟨ok.1, head.mpr ok.2⟩, ← row_bytes fit]
    have below := Discv5.LoadBE.reference_lt (rowBytes wire value)
    rw [show (rowBytes wire value).length = value.length by simp [rowBytes]] at below
    have power : 256 ^ value.length ≤ 256 ^ 2 := Nat.pow_le_pow_right (by decide) ok.1
    have word : Discv5.LoadBE.reference (rowBytes wire value) < 2 ^ 16 :=
      Nat.lt_of_lt_of_le below (power.trans_eq (by decide))
    rw [Option.map_some]
    change some (littleEndian 8 (BitVec.ofNat 16 (Discv5.LoadBE.reference (rowBytes wire value))).toNat) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt word]
  · rw [if_neg ok, if_neg (fun yes => ok ⟨yes.1, head.mp yes.2⟩)]; rfl

theorem ObservedEndpoints.port (seen : ObservedEndpoints s m prior)
    (slot : EndpointSlot) (size : slot.width = 8) (num : Val) :
    ObservedEndpoints s (flagWrite s (outputWrite s m slot.offset num) slot.presence)
      (prior.withSlot slot (littleEndian 8 num.toNat)) := by
  apply seen.patch
  · intro k w _ hi apart
    rw [size] at apart
    exact word_range _ _ _ _ (by cases slot <;> decide) (by omega) apart
  · rw [size, output_word, outputRead, outputWrite, read_write_word]

end Discv5.ENRDecode.X86_64
