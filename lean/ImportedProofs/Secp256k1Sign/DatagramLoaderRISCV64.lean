import ImportedProofs.Secp256k1Sign.DatagramNode
import ImportedProofs.Secp256k1Sign.DatagramPairedRISCV64

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList stackRegion regionSlice)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded)
open EthLibPacket.Networking.Discv5

/-- Platform images, permissions, and separation at the decoder call.
    The wrapper proves the live arguments and both input encodings. -/
structure DatagramLoader (linked : LinkedImage) (s : CPU) (packet : ByteList) : Prop where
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
  packetAccess : Readable s.mem (inputBuffer s packet.size)
  nodeIdAccess : Readable s.mem (nodeIdBuffer s)
  headerAccess : Writable s.mem (headerBuffer s)
  stackAccess : Writable s.mem (stackBuffer s)
  exclusive : ∀ p, (scope linked s packet.size).exclusive p → ¬(scope linked s packet.size).shared p
  headerStack : (headerBuffer s).Disjoint (stackBuffer s)

theorem DatagramLoader.entry {linked : LinkedImage} {s : CPU} {packet : ByteList} {nodeId : NodeId}
    (g : DatagramLoader linked s packet)
    (pc : s.pc = linkedAddress linked)
    (packetLayout : packet.WellFormed)
    (packetEncoding : EncodedByteList s.mem (s.reg 10) packet)
    (nodeIdEncoding : ∀ i : Fin 32, s.mem.read8 (s.reg 11 + BitVec.ofNat 64 i.val) = nodeId[i].toBitVec) :
    Entry linked s packet nodeId :=
  ⟨pc,g.loaded,g.wrapperExec,g.protocol,g.protocolAccess,
    g.ctrImage,g.ctrLiterals,g.ctrExec,g.constAccess,g.stackAvailable,
    g.stackAligned,g.argumentsAligned,g.linkAligned,g.linkOutside,packetLayout,
    g.packetAccess,packetEncoding,g.nodeIdAccess,nodeIdEncoding,g.headerAccess,
    g.stackAccess,g.exclusive,g.headerStack⟩

end Discv5.PacketDecode.RISCV64
