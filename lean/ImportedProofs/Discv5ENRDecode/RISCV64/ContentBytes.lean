import ImportedProofs.Discv5ENRDecode.RISCV64.SignedEntry
import ImportedProofs.Discv5ENRDecode.CanonicalRecordGeometry
import ImportedProofs.Discv5ENRDecode.ContentEncoding
import Equal.Discv5RLPHeaderRISCV64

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
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}
  {peers : List (Option (PeerWrite layout ram))} {groups : List (List Access)}

open AES128GHASH.RV64 (octets)
open EthLib.Networking.Enr (Enr)
open Portable (wireRowBytes acceptedPrefix)
open Discv5.Copy.RISCV64 (codeRegion)
open Crypto.ARM64.Imported (allPerm_true_iff)
variable {j n slotIndex site : Nat} {src dst : Addr} {before out : RegisterMachine}
  {placement : CopyLayout} {record : Enr} {key : ByteArray}

open EthLib.Serialization.Rlp (encode lengthPrefix)
open Rlp.Reference (prefix_exact prefixSize)
open Discv5.RLPHeader (ethlibReference)
variable {wire point : ByteArray}

theorem content_fits_wire (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : acceptedPrefix wire rows) : contentStart rows ≤ wire.size := by
  have fit := decode_rowsWithin parsed 1 shape.2.1.1
  rw [shape.2.1.2.2] at fit
  exact fit

def contentHeader (wire : ByteArray) (rows : Array Record) :=
  ethlibReference (BitVec.ofNat 64 (contentSize wire rows)) 192#64

def headerSize (wire : ByteArray) (rows : Array Record) := (contentHeader wire rows).length

theorem content_small (small : wire.size ≤ 300) : contentSize wire rows ≤ 236 := by
  unfold contentSize contentStart
  omega

theorem header_encoded (small : wire.size ≤ 300) {header : ByteArray}
    (h : lengthPrefix .list (contentSize wire rows) = .ok header) :
    contentHeader wire rows = header.data.toList.map UInt8.toBitVec := by
  have width := content_small (rows := rows) small
  have same : (BitVec.ofNat 64 (contentSize wire rows)).toNat = contentSize wire rows := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [contentHeader, ethlibReference, Discv5.RLPHeader.readEthLib, same, h, Except.map, Except.toOption]

theorem header_size (small : wire.size ≤ 300) : headerSize wire rows ≤ 2 := by
  have fit := content_small (rows := rows) small
  obtain ⟨header, h, size⟩ := prefix_exact .list (contentSize wire rows) (by change contentSize wire rows < 2^64; omega)
  rw [headerSize, header_encoded small h, List.length_map, Array.length_toList]
  change header.size ≤ 2
  rw [size, prefixSize]
  split
  · decide
  · have log : (contentSize wire rows).log2 < 8 := (Nat.log2_lt (by omega)).mpr (by omega)
    omega

def suffixRow (wire : ByteArray) (rows : Array Record) : Record :=
  ⟨.bytes, contentStart rows, contentSize wire rows, 1⟩

def signedSize (wire : ByteArray) (rows : Array Record) := headerSize wire rows + contentSize wire rows
def suffixSlot (wire : ByteArray) (rows : Array Record) := 72 + headerSize wire rows

theorem signed_bound (small : wire.size ≤ 300) : signedSize wire rows ≤ 238 := by
  have := header_size (rows := rows) small
  have := content_small (rows := rows) small
  unfold signedSize
  omega

theorem content_extent (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) :
    (suffixRow wire rows).offset + (suffixRow wire rows).length = wire.size :=
  Nat.add_sub_of_le (content_fits_wire parsed shape)

theorem RequiredRecord.signed (required : RequiredRecord wire rows record point)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) (small : wire.size ≤ 300) :
    ∃ header, lengthPrefix .list (contentSize wire rows) = .ok header ∧
      encode record.content = .ok (header ++ wireRowBytes wire (suffixRow wire rows)) := by
  obtain ⟨encodedSig, payload, head, sig, content, headerOk, wireBytes⟩ :=
    decodedRecordPayload required.decoded
  have offset := decodedSignatureEnd parsed shape.1 shape.2.1.1 shape.2.1.2.1
    shape.2.1.2.2 small sig required.size headerOk wireBytes
  have suffix : wireRowBytes wire (suffixRow wire rows) = payload := by
    rw [wireRowBytes, content_extent parsed shape]
    change wire.extract ((recordAt rows 1).offset + 64) wire.size = _
    rw [offset, recordSuffix sig content headerOk (decodedRecordEncoding required.decoded)]
  have size : contentSize wire rows = payload.size := by
    have len := bytes_len (content_extent parsed shape).le
    rw [suffix] at len
    exact len.symm
  have bound := content_small (rows := rows) small
  obtain ⟨header, proof, _⟩ := Rlp.Reference.prefix_exact .list (contentSize wire rows)
    (by change contentSize wire rows < 2^64; omega)
  refine ⟨header, proof, ?_⟩
  rw [size] at proof
  rw [suffix]
  exact encodeSignedContent content proof

end Discv5.ENRDecode.RISCV64
