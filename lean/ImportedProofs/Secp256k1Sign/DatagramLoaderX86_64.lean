import ImportedProofs.Secp256k1Sign.DatagramNode
import ImportedProofs.Secp256k1Sign.DatagramPairedX86_64

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.AES128CTR.X86_64 (CtrCodeLoaded CtrCodeAuthority CtrLiteralsLoaded codeBytes literalRegion literalsOffset literals canonicalSpan)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.X86_64 (byteView)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)

/-- Platform images, permissions, and separation at the decoder call.
    The wrapper proves the live arguments and both input encodings. -/
structure DatagramLoader (p : Program) (a : Authority) (s : Cpu) (packet : ByteList) : Prop where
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
  packetPlaced : (packetRegion s packet.size).Valid
  nodePlaced : (nodeIdRegion s).Valid
  headerPlaced : (headerRegion s).Valid
  protocolBytes : Bytes s.mem p.protocol.base Discv5.PacketDecode.X86_64.protocolBytes

theorem DatagramLoader.entry {p : Program} {a : Authority} {s : Cpu} {packet : ByteList} {node : NodeId}
    (g : DatagramLoader p a s packet)
    (pc : s.rip = p.wrapper)
    (live : s.ms = none)
    (packetLayout : packet.WellFormed)
    (packetBytes : EncodedByteList (byteView s.mem) s.regs.rdi packet)
    (nodeBytes : Bytes s.mem s.regs.rsi node.toList) :
    Entry p a s packet node :=
  ⟨pc,live,g.direction,g.relocations,g.images,
    g.wrapperPlaced,g.copyPlaced,g.loadBEPlaced,g.ctrPlaced,g.literalsPlaced,
    g.protocolPlaced,g.callerCopyApart,g.callerLoadBEApart,g.ctrRights,g.code,
    g.read,g.write,g.authorityScope,g.apart,g.stackHeader,
    g.stackLow,g.stackHigh,g.stackAlign,g.returnedSP,g.returnedPC,
    g.returnExecutable,g.returnOutside,packetLayout,g.packetPlaced,packetBytes,
    g.nodePlaced,nodeBytes,g.headerPlaced,g.protocolBytes⟩

end Discv5.PacketDecode.X86_64
