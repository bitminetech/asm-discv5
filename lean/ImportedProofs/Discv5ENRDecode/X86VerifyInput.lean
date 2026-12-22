import ImportedProofs.Discv5ENRDecode.X86VerifySetup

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

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {p : Val} {extent : Nat}

open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.Baseline (CallAccess)

open Discv5.IDVerify.X86_64 (verifierRegion hash_digest_octets)
open Discv5.IDVerify.Supplier.X86_64 (fullFamily)
variable {child : Authority} {trace : List Event} {back : Val}
open EthLib.Networking.Enr (Enr)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (memoryBytes32)
variable {record : Enr} {key : ByteArray} {initial : Mem} {capacity : Nat} {bytes : List UInt8}

open Discv5.Imported.Secp256k1Verify (inputOfBytes)
variable {data : ByteArray}

open Discv5.IDVerify.Supplier (rawInput rawResult raw_memory)
open Discv5.IDVerify.Supplier.X86_64 (value)

def nativeInput (t : Cpu) :=
  rawInput (byteView t.mem) (t.regs.get .rdi) (t.regs.get .rsi) (t.regs.get .rdx)

theorem native_value (t : Cpu) : value t = rawResult (nativeInput t) := by
  rw [value,Crypto.Secp256k1.Verify.X86_64.expected]
  exact raw_memory _ _ _ _

def verifyInput (key data : ByteArray) (record : Enr) :=
  (key.data.toList, (keccak256 data).toArray.toList, record.signature.data.toList)

structure VerifyBytes (s t : Cpu) (record : Enr) (key data : ByteArray) : Prop where
  keyBytes : publishedKey s t.mem = key.data.toList
  digestBytes : memoryBytes32 (byteView t.mem) (digestPtr s) = (keccak256 data).map UInt8.toBitVec
  signatureBytes : readOctets t.mem (signaturePtr s) 64 = record.signature.data.toList

theorem VerifyBytes.input (vals : VerifyBytes s t record key data)
    (ctx : ScanContext base layout a s extent off wire) (w : WorkBuffer base a s off wire)
    (regs : ParseRegisters s (verifySetup t))
    (b : VerifyBoundary (verifyBase base layout) (base + 1139#64) s (verifyChild base layout t)) :
    nativeInput (verifyChild base layout t) = verifyInput key data record := by
  have out := Edge.verify.output regs ctx.mapping.toClearRights
  have buf := w.link_frame regs ctx.mapping.toClearRights .verify
  have keyKeep := out.subrange (by decide : 32 + 33 ≤ 3208)
  have digestKeep := buf.subrange (by decide : 440 + 32 ≤ 480)
  have sigKeep := buf.subrange (by decide : 8 + 64 ≤ 480)
  have kb : readOctets (verifyChild base layout t).mem (compressedPtr s) 33 = key.data.toList :=
    keyKeep.octets.trans vals.keyBytes
  have db : readOctets (verifyChild base layout t).mem (digestPtr s) 32 = (keccak256 data).toArray.toList := by
    refine digestKeep.octets.trans ?_
    change readOctets t.mem (digestPtr s) 32 = _
    rw [readOctets, copied_octets]
    exact hash_digest_octets vals.digestBytes
  have sb : readOctets (verifyChild base layout t).mem (signaturePtr s) 64 = record.signature.data.toList :=
    sigKeep.octets.trans vals.signatureBytes
  simp only [readOctets, copied_octets] at kb db sb
  rw [nativeInput,rawInput, b.key, b.digest, b.signature, kb, db, sb]
  rfl

end Discv5.ENRDecode.X86_64
