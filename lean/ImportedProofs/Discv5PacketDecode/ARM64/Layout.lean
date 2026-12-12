import Models.Discv5PacketDecodeARM64
import Reference.Discv5PacketDecode
import Equal.Discv5CopyARM64
import Equal.Discv5LoadBEARM64
import Proofs.AES128CTR.ARM64WrapperBaseline

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256 (stackRegion EncodedByteList)
open Crypto.AES128CTR.ARM64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded literalAddress literals)
open EthLibPacket.Networking.Discv5

abbrev ByteList := Crypto.Reference.ByteList

def inputBuffer (s : State) (extent : Nat) : Region := ⟨s.readReg64 .x0, extent⟩
def nodeIdBuffer (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
def headerBuffer (s : State) : Region := ⟨s.readReg64 .x2, 1064⟩
def stackBuffer (s : State) : Region := stackRegion s.sp 2560
def saveBuffer (s : State) : Region := stackRegion s.sp 96
def localBase (s : State) : Addr := s.sp - 1136#64

def imageRegion (base : Addr) : Region := ⟨base, 644⟩
def formatRegion (base : Addr) : Region := ⟨base + protocolOffset, 6⟩

def ctrRegion (base : Addr) (r : CtrRoutine) : Region :=
  ⟨r.address base, (r.program base).code.length⟩

def literalRegion (base : Addr) : Region := ⟨literalAddress base, literals.size⟩

def executable (base copy ctr loadBE : Addr) (p : Addr) : Prop :=
  (imageRegion base).Contains p ∨ (⟨copy, 48⟩ : Region).Contains p ∨
    (⟨loadBE, 32⟩ : Region).Contains p ∨ ∃ r : CtrRoutine, (ctrRegion ctr r).Contains p

def scope (base copy ctr loadBE : Addr) (s : State) (inputExtent : Nat) : BorrowScope where
  shared p := (inputBuffer s inputExtent).Contains p ∨ (nodeIdBuffer s).Contains p ∨
    (formatRegion base).Contains p ∨ (literalRegion ctr).Contains p ∨ executable base copy ctr loadBE p
  exclusive p := (headerBuffer s).Contains p ∨ (stackBuffer s).Contains p

structure Readable (memory : Memory) (region : Region) : Prop where
  valid : region.Valid
  bytes : ∀ p, region.Contains p → memory.canRead p 1 = true

structure Writable (memory : Memory) (region : Region) : Prop extends Readable memory region where
  writes : ∀ p, region.Contains p → memory.canWrite p 1 = true

structure Entry (base copy ctr loadBE : Addr) (calls : CallWords) (s : State)
    (packet : ByteList) (nodeId : NodeId) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  relocations : Relocations base copy ctr loadBE calls
  wrapperImage : (program base calls).CodeLoaded s.mem
  copyImage : (Discv5.Copy.ARM64.program copy).CodeLoaded s.mem
  loadBEImage : (Discv5.LoadBE.ARM64.program loadBE).CodeLoaded s.mem
  ctrPlacement : ∀ r : CtrRoutine, (ctrRegion ctr r).Disjoint (imageRegion base)
  ctrImage : CtrCodeLoaded ctr s.mem
  ctrLiterals : CtrLiteralsLoaded ctr s.mem
  format : ∀ i : Fin 6, s.mem.read8 (base + protocolOffset + BitVec.ofNat 64 i.val) =
    protocolBytes[i.val]!
  formatAccess : Readable s.mem (formatRegion base)
  stackAvailable : 2560 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  argumentAligned : ∀ r ∈ ([Reg.x0, .x1, .x2] : List Reg), (s.readReg64 r).toNat % 8 = 0
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  linkOutside : ¬ executable base copy ctr loadBE (s.readReg64 .lr)
  packetSize : packet.size < 2^64
  packetLayout : packet.WellFormed
  packetAccess : Readable s.mem (inputBuffer s packet.size)
  packetEncoding : EncodedByteList s.mem (s.readReg64 .x0) packet
  nodeIdAccess : Readable s.mem (nodeIdBuffer s)
  nodeIdEncoding : ∀ i : Fin 32, s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = nodeId[i].toBitVec
  headerAccess : Writable s.mem (headerBuffer s)
  stackAccess : Writable s.mem (stackBuffer s)
  exclusive : ∀ p, (scope base copy ctr loadBE s packet.size).exclusive p →
    ¬ (scope base copy ctr loadBE s packet.size).shared p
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

end Discv5.PacketDecode.ARM64
