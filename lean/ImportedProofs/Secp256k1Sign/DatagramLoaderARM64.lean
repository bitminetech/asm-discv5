import ImportedProofs.Secp256k1Sign.DatagramNode
import ImportedProofs.Secp256k1Sign.DatagramPairedARM64

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256 (stackRegion EncodedByteList)
open Crypto.AES128CTR.ARM64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded literalAddress literals)
open EthLibPacket.Networking.Discv5

/-- Platform images, permissions, and separation at the decoder call.
    The wrapper proves the live arguments and both input encodings. -/
structure DatagramLoader (base copy ctr loadBE : Addr) (calls : CallWords) (s : State)
    (packet : ByteList) : Prop where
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
  packetAccess : Readable s.mem (inputBuffer s packet.size)
  nodeIdAccess : Readable s.mem (nodeIdBuffer s)
  headerAccess : Writable s.mem (headerBuffer s)
  stackAccess : Writable s.mem (stackBuffer s)
  exclusive : ∀ p, (scope base copy ctr loadBE s packet.size).exclusive p →
    ¬ (scope base copy ctr loadBE s packet.size).shared p
  headerStack : (headerBuffer s).Disjoint (stackBuffer s)

theorem DatagramLoader.entry {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId}
    (g : DatagramLoader base copy ctr loadBE calls s packet)
    (pc : s.pc = base)
    (live : s.status = .Running)
    (packetSize : packet.size < 2^64)
    (packetLayout : packet.WellFormed)
    (packetEncoding : EncodedByteList s.mem (s.readReg64 .x0) packet)
    (nodeIdEncoding : ∀ i : Fin 32, s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = nodeId[i].toBitVec) :
    Entry base copy ctr loadBE calls s packet nodeId :=
  ⟨pc,live,g.relocations,g.wrapperImage,g.copyImage,
    g.loadBEImage,g.ctrPlacement,g.ctrImage,g.ctrLiterals,g.format,
    g.formatAccess,g.stackAvailable,g.stackAligned,g.argumentAligned,g.linkAligned,
    g.linkOutside,packetSize,packetLayout,g.packetAccess,packetEncoding,
    g.nodeIdAccess,nodeIdEncoding,g.headerAccess,g.stackAccess,g.exclusive,
    g.headerStack⟩

end Discv5.PacketDecode.ARM64
