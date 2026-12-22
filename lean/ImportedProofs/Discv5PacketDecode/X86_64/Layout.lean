import ImportedProofs.Discv5PacketDecode.X86_64.Replay
import ImportedProofs.Discv5PacketDecode.X86_64.Protocol
import Reference.Discv5PacketDecode
import Requirements.Discv5LoadBEX86_64
import Requirements.Discv5CopyX86_64
import Proofs.AES128CTR.X86WrapperBaseline

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.AES128CTR.X86_64 (CtrCodeLoaded CtrCodeAuthority CtrLiteralsLoaded codeBytes literalRegion literalsOffset literals canonicalSpan)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.X86_64 (byteView)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)

abbrev ByteList := Crypto.Reference.ByteList

structure Program where
  wrapper : Val
  copy : Val
  ctr : Val
  loadBE : Val
  calls : CallWords

def packetRegion (s : Cpu) (n : Nat) : Region := ⟨s.regs.rdi, n⟩
def nodeIdRegion (s : Cpu) : Region := ⟨s.regs.rsi, 32⟩
def headerRegion (s : Cpu) : Region := ⟨s.regs.rdx, 1064⟩
def returnRegion (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩

/-- The decoder uses 1,112 bytes before CALL. The pushed child continuation
and the imported CTR frame leave the lowest address at entry RSP minus 2,544. -/
def stackRegion (s : Cpu) : Region := ⟨s.regs.rsp - 2544#64, 2544⟩
def Program.code (p : Program) : Region := ⟨p.wrapper, extent⟩
def Program.protocol (p : Program) : Region := ⟨p.wrapper + BitVec.ofNat 64 protocolOffset, 6⟩
def Program.copyCode (p : Program) : Region := ⟨p.copy, Copy.Image.x86_64.length⟩
def Program.loadBECode (p : Program) : Region := ⟨p.loadBE, LoadBE.Image.x86_64Bytes.length⟩

def Program.executable (p : Program) (address : Val) : Prop :=
  p.code.Contains address ∨ p.copyCode.Contains address ∨ p.loadBECode.Contains address ∨ codeBytes p.ctr address

/-- The caller lends the continuation as shared text. Its execute grant must be
    protected even though the address lies outside the decoder and its callees. -/
def Program.scope (p : Program) (s : Cpu) (n : Nat) : BorrowScope where
  shared address :=
    (packetRegion s n).Contains address ∨ (nodeIdRegion s).Contains address ∨
    (returnRegion s).Contains address ∨ p.protocol.Contains address ∨
    (literalRegion p.ctr).Contains address ∨ p.executable address ∨
    address = s.mem.readSize .q s.regs.rsp
  exclusive address := (headerRegion s).Contains address ∨ (stackRegion s).Contains address

structure Images (p : Program) (s : Cpu) : Prop where
  wrapper : ImageLoaded p.wrapper p.calls s.mem
  copy : Discv5.Copy.X86_64.ImageLoaded p.copy s.mem
  loadBE : Discv5.LoadBE.X86_64.ImageLoaded p.loadBE s.mem
  ctr : CtrCodeLoaded p.ctr s
  literals : CtrLiteralsLoaded p.ctr s.mem

def Bytes (m : Mem) (b : Val) (bytes : List UInt8) : Prop :=
  ∀ i (inside : i < bytes.length), m.read (b + BitVec.ofNat 64 i) = bytes[i].toBitVec

structure Entry (p : Program) (a : Authority) (s : Cpu) (packet : ByteList) (node : NodeId) : Prop where
  pc : s.rip = p.wrapper
  live : s.ms = none
  direction : s.flags.df = false
  relocations : Relocations p.wrapper p.copy p.ctr p.loadBE p.calls
  images : Images p s
  wrapperPlaced : p.code.Valid
  copyPlaced : p.copyCode.Valid
  loadBEPlaced : p.loadBECode.Valid
  ctrPlaced : canonicalSpan p.ctr (literalsOffset + literals.size)
  literalsPlaced : (literalRegion p.ctr).Valid
  protocolPlaced : p.protocol.Valid
  callerCopyApart : p.code.Disjoint p.copyCode
  callerLoadBEApart : p.code.Disjoint p.loadBECode
  ctrRights : CtrCodeAuthority p.ctr a
  code : ∀ address, p.executable address → a.executable address
  read : ∀ address, (p.scope s packet.size).protected address → Readable a address
  write : ∀ address, (p.scope s packet.size).exclusive address → Writable a address
  authorityScope : ScopedAuthority (p.scope s packet.size) a
  apart : ∀ address, (p.scope s packet.size).shared address → ¬(p.scope s packet.size).exclusive address
  stackHeader : (stackRegion s).Disjoint (headerRegion s)
  stackLow : 2544 ≤ s.regs.rsp.toNat
  stackHigh : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  returnedSP : canonical (s.regs.rsp + 8#64) = true
  returnedPC : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnExecutable : a.executable (s.mem.readSize .q s.regs.rsp)
  returnOutside : ¬p.executable (s.mem.readSize .q s.regs.rsp)
  packetLayout : packet.WellFormed
  packetPlaced : (packetRegion s packet.size).Valid
  packetBytes : EncodedByteList (byteView s.mem) s.regs.rdi packet
  nodePlaced : (nodeIdRegion s).Valid
  nodeBytes : Bytes s.mem s.regs.rsi node.toList
  headerPlaced : (headerRegion s).Valid
  protocolBytes : Bytes s.mem p.protocol.base Discv5.PacketDecode.X86_64.protocolBytes

def authEncoding (m : Mem) (header : Val) : Authdata → Prop
  | .message id => Bytes m (header + 40#64) id.toList
  | .whoareyou nonce seq =>
    Bytes m (header + 72#64) nonce.toList ∧ m.readSize .q (header + 88#64) = seq.toBitVec
  | .handshake id signature ephKey record =>
    Bytes m (header + 40#64) id.toList ∧ Bytes m (header + 96#64) signature.data.toList ∧
      Bytes m (header + 160#64) ephKey.data.toList ∧
      EncodedByteList (byteView m) (header + 200#64) ⟨324, 24, record⟩

def emptyRecord (m : Mem) (header : Val) : Authdata → Prop
  | .handshake .. => True
  | _ => EncodedByteList (byteView m) (header + 200#64) ⟨324, 24, ByteArray.empty⟩

structure HeaderEncoding (m : Mem) (header : Val) (value : Header) : Prop where
  iv : Bytes m header value.maskingIv.toList
  nonce : Bytes m (header + 16#64) value.nonce.toList
  flag : m.readSize .q (header + 32#64) = value.authdata.flag.toBitVec.zeroExtend 64
  authentication : authEncoding m header value.authdata
  record : emptyRecord m header value.authdata
  associated : EncodedByteList (byteView m) (header + 528#64) ⟨536, 24, ⟨value.associated.toArray⟩⟩

end Discv5.PacketDecode.X86_64
