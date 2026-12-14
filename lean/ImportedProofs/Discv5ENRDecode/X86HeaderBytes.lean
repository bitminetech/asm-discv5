import ImportedProofs.Discv5ENRDecode.X86HeaderRun
import Proofs.Discv5StoreBEX86_64Contract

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
open Rlp.Reference (prefix_exact prefixSize)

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

theorem HeaderRun.bytes (run : HeaderRun base layout a s t u wire rows obs)
    (small : wire.size ≤ 300) {header : ByteArray}
    (h : lengthPrefix .list (contentSize wire rows) = .ok header) :
    readOctets u.mem (contentPtr s) (headerSize wire rows) = header.data.toList := by
  have bound := header_size (rows := rows) small
  have len : headerSize wire rows = header.data.toList.length := by
    rw [headerSize, header_encoded small h, List.length_map]
  have atByte (i : Nat) (hi : i < header.data.toList.length) :
      u.mem.read (contentPtr s + BitVec.ofNat 64 i) = header.data.toList[i].toBitVec := by
    rw [run.mem]
    have valid : i < (contentHeader wire rows).length := by
      change i < headerSize wire rows
      rw [len]; exact hi
    rw [Discv5.StoreBE.X86_64.writeBytes_get _ _ _ _ valid (Nat.le_trans bound (by decide))]
    simp only [header_encoded small h, List.getElem_map]
  rw [readOctets, len, read_copy_bytes atByte, List.map_map]
  exact List.map_id _

end Discv5.ENRDecode.X86_64
