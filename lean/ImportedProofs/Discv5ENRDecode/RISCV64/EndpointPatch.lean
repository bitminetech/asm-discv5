import Proofs.Discv5LoadBE
import ImportedProofs.Discv5ENRDecode.RISCV64.EndpointView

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

theorem ObservedEndpoints.patch (seen : ObservedEndpoints s m prior) (b : Buffers s input size)
    {bytes : List UInt8}
    (held : ∀ k width, 80 ≤ k → k + width ≤ 128 →
      (k + width ≤ slot.offset ∨ slot.offset + slot.width ≤ k) → Held s m m' k width)
    (written : outputBytes s m' slot.offset slot.width = bytes) :
    ObservedEndpoints s (setFlag s m' slot.presence) (prior.withSlot slot bytes) := by
  constructor
  · intro tag
    have bound : tag.offset + tag.width ≤ 120 := by cases tag <;> decide
    rw [(b.hold_flag (j := tag.offset) (len := tag.width) (by omega) (.inl bound) m' slot.presence).bytes]
    by_cases same : tag = slot
    · subst tag
      simpa [EndpointBytes.withSlot] using written
    · have separate : tag.offset + tag.width ≤ slot.offset ∨ slot.offset + slot.width ≤ tag.offset := by
        cases tag <;> cases slot <;> first | exact (same rfl).elim | decide
      rw [(held _ _ (by cases tag <;> decide) (by omega) separate).bytes, seen.field]
      simp [EndpointBytes.withSlot, same]
  · have previous := (held 120 8 (by decide) (by decide) (by cases slot <;> decide)).word
    change (m'.write64 (fieldPtr s 120) (m'.read64 (fieldPtr s 120) ||| slot.presence)).read64
      (fieldPtr s 120) = _
    rw [read64_write64, previous, seen.presence, EndpointBytes.withSlot_mask]
  · rw [(b.hold_flag (j := 84) (len := 4) (by decide) (by decide) m' slot.presence).bytes,
      (held 84 4 (by decide) (by decide) (by cases slot <;> decide)).bytes, seen.padding]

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


theorem ObservedEndpoints.port (seen : ObservedEndpoints s m prior) (b : Buffers s input size)
    (slot : EndpointSlot) (width : slot.width = 8) (num : Addr) :
    ObservedEndpoints s (setPort s m slot.offset slot.presence num)
      (prior.withSlot slot (littleEndian 8 num.toNat)) := by
  apply seen.patch b
  · intro k w _ hi apart
    rw [width] at apart
    exact b.hold_word (k := slot.offset) (by omega) (by cases slot <;> decide) apart _ _
  · rw [width, output_word]
    unfold fieldPtr
    rw [read64_write64]

theorem ObservedEndpoints.address (seen : ObservedEndpoints s m prior) (b : Buffers s input size)
    (slot : EndpointSlot) (len : value.length = slot.width) (fit : value.offset + value.length ≤ input.bytes.size)
    (bytes : ∀ k, k < input.bytes.size → m.read8 (wireAddr s input k) = input.bytes.data[k]!.toBitVec) :
    ObservedEndpoints s (setFlag s (moved m (payloadStart s input value) (fieldPtr s slot.offset)
      slot.width) slot.presence) (prior.withSlot slot (rowBytes input.bytes value)) := by
  apply seen.patch b
  · intro k w _ hi apart
    exact b.hold_move (k := slot.offset) (width := slot.width)
      (by omega) (by cases slot <;> decide) apart _ _
  · exact b.copied (by cases slot <;> decide) len fit bytes

end Discv5.ENRDecode.RISCV64
