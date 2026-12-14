import ImportedProofs.Discv5PacketDecode.RISCV64.Linear
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.AES128CTR.RISCV64ExpandRegions
import Proofs.AES128CTR.RISCV64Literals
import Requirements.Discv5CopyRISCV64
import Requirements.Discv5LoadBERISCV64
import Reference.Discv5PacketDecode

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList stackRegion regionSlice)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded)
open EthLibPacket.Networking.Discv5

def inputBuffer (s : CPU) (bytes : Nat) : Region := ⟨s.reg 10, bytes⟩
def nodeIdBuffer (s : CPU) : Region := ⟨s.reg 11, 32⟩
def headerBuffer (s : CPU) : Region := ⟨s.reg 12, 1064⟩
def stackBuffer (s : CPU) : Region := stackRegion (s.reg 2) 2640
def frameBase (s : CPU) : Addr := s.reg 2 - 1152#64
def savedBuffer (s : CPU) : Region := regionSlice (stackBuffer s) 1488 104
def maskInput (s : CPU) : Region := regionSlice (stackBuffer s) 1600 520
def maskOutput (s : CPU) : Region := regionSlice (stackBuffer s) 2120 520

def imageRegion (linked : LinkedImage) : Region := ⟨linkedAddress linked, fetchExtent⟩
def protocolRegion (linked : LinkedImage) : Region := ⟨literalAddress linked, protocolBytes.length⟩

def ctrRegion (linked : LinkedImage) (routine : CtrRoutine) : Region :=
  ⟨routine.address (ctrAddress linked), Crypto.Keccak256.byteLength routine.bytes + 2⟩

def constantRegion (linked : LinkedImage) : Region :=
  Crypto.AES128CTR.RISCV64.constantRegion (ctrAddress linked)

def executable (linked : LinkedImage) (p : Addr) : Prop :=
  (imageRegion linked).Contains p ∨
    (Discv5.Copy.RISCV64.codeRegion (copyAddress linked)).Contains p ∨
    (Discv5.LoadBE.RISCV64.textRegion (loadBEAddress linked)).Contains p ∨
    ∃ routine, (ctrRegion linked routine).Contains p

def scope (linked : LinkedImage) (s : CPU) (bytes : Nat) : BorrowScope where
  shared p := (inputBuffer s bytes).Contains p ∨ (nodeIdBuffer s).Contains p ∨
    (protocolRegion linked).Contains p ∨ (constantRegion linked).Contains p ∨ executable linked p
  exclusive p := (headerBuffer s).Contains p ∨ (stackBuffer s).Contains p

structure Readable (memory : Memory) (region : Region) : Prop where
  valid : region.Valid
  bytes : ∀ p, region.Contains p → memory.canRead p 1 = true

structure Writable (memory : Memory) (region : Region) : Prop extends Readable memory region where
  writes : ∀ p, region.Contains p → memory.canWrite p 1 = true

structure Entry (linked : LinkedImage) (s : CPU) (packet : ByteList) (nodeId : NodeId) : Prop where
  pc : s.pc = linkedAddress linked
  loaded : WrapperLoaded linked (linkedAddress linked) s.mem
  wrapperExec : s.mem.canExec (linkedAddress linked) fetchExtent = true
  protocol : ∀ i : Fin protocolBytes.length,
    s.mem.read8 (literalAddress linked + BitVec.ofNat 64 i.val) = protocolBytes[i]
  protocolAccess : Readable s.mem (protocolRegion linked)
  ctrImage : CtrCodeLoaded (ctrAddress linked) s.mem
  ctrLiterals : CtrLiteralsLoaded (ctrAddress linked) s.mem
  ctrExec : ∀ routine, s.mem.canExec (ctrRegion linked routine).base (ctrRegion linked routine).bytes = true
  constAccess : Readable s.mem (constantRegion linked)
  stackAvailable : 2640 ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  argumentsAligned : ∀ r ∈ ([10, 11, 12] : List Reg), (s.reg r).toNat % 8 = 0
  linkAligned : (s.reg 1).toNat % 2 = 0
  linkOutside : ¬executable linked (s.reg 1)
  packetLayout : packet.WellFormed
  packetAccess : Readable s.mem (inputBuffer s packet.size)
  packetEncoding : EncodedByteList s.mem (s.reg 10) packet
  nodeIdAccess : Readable s.mem (nodeIdBuffer s)
  nodeIdEncoding : ∀ i : Fin 32, s.mem.read8 (s.reg 11 + BitVec.ofNat 64 i.val) = nodeId[i].toBitVec
  headerAccess : Writable s.mem (headerBuffer s)
  stackAccess : Writable s.mem (stackBuffer s)
  exclusive : ∀ p, (scope linked s packet.size).exclusive p → ¬(scope linked s packet.size).shared p
  headerStack : (headerBuffer s).Disjoint (stackBuffer s)

def Bytes (m : Memory) (address : Addr) (bytes : List UInt8) : Prop :=
  ∀ i (inside : i < bytes.length), m.read8 (address + BitVec.ofNat 64 i) = bytes[i].toBitVec

def authEncoding (m : Memory) (header : Addr) : Authdata → Prop
  | .message id => Bytes m (header + 40#64) id.toList
  | .whoareyou nonce seq => Bytes m (header + 72#64) nonce.toList ∧ m.read64 (header + 88#64) = seq.toBitVec
  | .handshake id signature ephKey record =>
    Bytes m (header + 40#64) id.toList ∧ Bytes m (header + 96#64) signature.data.toList ∧
      Bytes m (header + 160#64) ephKey.data.toList ∧
      EncodedByteList m (header + 200#64) ⟨324, 24, record⟩

def recordCountZero (m : Memory) (header : Addr) : Authdata → Prop
  | .handshake .. => True
  | _ => EncodedByteList m (header + 200#64) ⟨324, 24, ByteArray.empty⟩

structure HeaderEncoding (m : Memory) (header : Addr) (value : Header) : Prop where
  iv : Bytes m header value.maskingIv.toList
  nonce : Bytes m (header + 16#64) value.nonce.toList
  flag : m.read64 (header + 32#64) = value.authdata.flag.toBitVec.zeroExtend 64
  authentication : authEncoding m header value.authdata
  emptyRecord : recordCountZero m header value.authdata
  associated : EncodedByteList m (header + 528#64) ⟨536, 24, ⟨value.associated.toArray⟩⟩

theorem image_fits (linked : LinkedImage) : (imageRegion linked).Valid := by
  unfold Region.Valid
  cases linked <;> decide +kernel

theorem image_aligned (linked : LinkedImage) : (linkedAddress linked).toNat % 4 = 0 := by
  cases linked <;> decide +kernel

end Discv5.PacketDecode.RISCV64
