import ImportedProofs.Discv5PacketDecode.RISCV64.NonceSetup

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (sameExec TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  ScheduledCopyPath ObservationGranted NativeEffects applyPeer fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement publicTrace)
open Discv5.Random.RISCV64 (CopyRegionGrant)
open Discv5.MessageDecrypt.RISCV64 (CopyResult)
open Crypto.ARM64.Imported (caller_region_read)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 18000
set_option maxHeartbeats 450000

open Discv5.Reseed.RISCV64 (SamePermission)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
  {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
  {placement : Placement}

open Crypto.AES128CTR.RISCV64 hiding constantRegion literalAddress Op
open Crypto.ChaCha20 (atByte)
open EthLibPacket.Networking.Discv5 (maskingKey)
open EthLibPacket.Cryptography.Aes (Block)
open Discv5.MessageDecrypt.RISCV64 (restoreRights noLogicalOutsideWrite)
open Crypto.Baseline (CallAccess)
open LeanRV64D
variable {iv : Block} {t : CPU}

open EthLibPacket.Networking.Discv5 (Authdata PROTOCOL_ID mask)
variable {plain : List UInt8} {flag : UInt8} {nonce : Vector UInt8 12}

structure StaticReady (linked : LinkedImage) (initial : CPU) (packet : ByteList) (iv : Block)
    (plain : List UInt8) (flag : UInt8) (nonce : Vector UInt8 12) (s : CPU) : Prop where
  live : Live linked initial packet s
  plainBytes : Bytes s.mem (clearBase initial) plain
  vector : Bytes s.mem (initial.reg 12) iv.toList
  nonceBytes : Bytes s.mem (initial.reg 12 + 16#64) nonce.toList
  flagValue : s.mem.read64 (initial.reg 12 + 32#64) = flag.toBitVec.zeroExtend 64
  clear : s.reg 22 = clearBase initial
  kind : s.reg 23 = flag.toBitVec.zeroExtend 64

theorem NonceSetup.done (entry : Entry linked initial packet node)
    (fields : Fields packet node iv plain flag nonce)
    (args : NonceSetup linked initial packet iv plain flag nonce s)
    (copied : HeaderCopied linked initial packet s t 232 16 nonce.toList) :
    StaticReady linked initial packet iv plain flag nonce t ∧ t.pc = linkedAddress linked + 236#64 := by
  have writes := copied.writes
  rw [Vector.length_toList] at writes
  refine ⟨⟨copied.live, writes.clear entry (by decide) fields.range.2 args.plainBytes,
    writes.iv_bytes (by decide) (by decide) args.vector, copied.copied,
    (writes.word (by decide) 32 (by decide) (by decide)).trans args.flagValue,
    (copied.keep 22 (by decide)).trans args.clear, (copied.keep 23 (by decide)).trans args.kind⟩, ?_⟩
  rw [copied.returned, resumePC, callPC, BitVec.add_assoc]
  rfl

theorem StaticReady.readonly (old : StaticReady linked initial packet iv plain flag nonce s)
    (mem : t.mem = s.mem)
    (same : ∀ r ∈ ([2,18,19,20,21,22,23] : List Reg), t.reg r = s.reg r) :
    StaticReady linked initial packet iv plain flag nonce t := by
  refine ⟨old.live.readonly mem (same 2 (by decide)) (same 18 (by decide)) (same 19 (by decide))
    (same 20 (by decide)) (same 21 (by decide)), ?_, ?_, ?_, ?_,
    (same 22 (by decide)).trans old.clear, (same 23 (by decide)).trans old.kind⟩
  all_goals rw [mem]
  · exact old.plainBytes
  · exact old.vector
  · exact old.nonceBytes
  · exact old.flagValue

end Discv5.PacketDecode.RISCV64
