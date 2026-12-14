import ImportedProofs.Discv5ENRDecode.X86HeaderFrame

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

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64 (Observation readBytes)
open Crypto.X86_64 (Event)
open EthLib.Networking.Enr (Enr)

variable {sig : Record} {src dst : Val} {events : List Observation} {record : Enr} {point : ByteArray}

open Discv5.Bucket.X86_64 (offset_in)
open Discv5.RLPHeader.X86_64 (Access Entry ImageLoaded continuation code output result returnSlot)
open Discv5.RLPHeader (ValidBase reference_bound ethlibReference ethlibReference_eq)
variable {obs : List Access}

open Discv5.RLPHeader.X86_64 (Completed Granted protectedState writeBytes)
open EthLib.Serialization.Rlp (lengthPrefix)
open EthLib.Serialization.Rlp (encode)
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
  Nat.add_sub_of_le (content_fits parsed shape)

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

end Discv5.ENRDecode.X86_64
