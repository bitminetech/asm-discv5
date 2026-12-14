import ImportedProofs.Discv5PacketDecode.RISCV64.VersionStage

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

open EthLibPacket.Networking.Discv5 (PROTOCOL_ID)

def staticSites (linked : LinkedImage) (plain : List UInt8) :=
  if plain.take 6 = PROTOCOL_ID then protocolSites linked plain ++ (versionSites ++ [versionBranchSite])
  else protocolSites linked plain

def staticValid (plain : List UInt8) :=
  plain.take 6 = PROTOCOL_ID ∧ (plain.drop 6).take 2 ≠ [0, 0]

instance (plain : List UInt8) : Decidable (staticValid plain) := by
  unfold staticValid; infer_instance

theorem static_stage {plain : List UInt8} (entry : Entry linked initial packet node)
    (live : Live linked initial packet s) (pc : s.pc = resumePC linked ctrSite)
    (bytes : Bytes s.mem (clearBase initial) plain) (size : 8 ≤ plain.length) (initVector : Block) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s (staticSites linked plain) out ∧
      Live linked initial packet out ∧ out.mem = s.mem ∧ out.reg 22 = clearBase initial ∧
      ((plain.take 6 = PROTOCOL_ID ∧ (plain.drop 6).take 2 ≠ [0, 0] ∧
        out.pc = linkedAddress linked + 214#64) ∨
       (decodeClear packet.bytes.size initVector plain = none ∧ ¬ staticValid plain ∧
        out.pc = linkedAddress linked + 540#64)) := by
  obtain ⟨q, path, next, mem, clear, ok | bad⟩ :=
    protocol_stage entry live pc bytes (by omega)
  · rw [staticSites, if_pos ok.1]
    obtain ⟨out, path', next', mem', clear', good | zero⟩ :=
      version_stage entry next ok.2 clear (mem.symm ▸ bytes) size
    · exact ⟨out, path.append path', next', mem'.trans mem, clear', .inl ⟨ok.1, good⟩⟩
    · refine ⟨out, path.append path', next', mem'.trans mem, clear', .inr ⟨?_, fun h => h.2 zero.1, zero.2⟩⟩
      simp only [decodeClear, if_neg (not_not_intro ok.1), if_pos zero.1]
  · rw [staticSites, if_neg bad.1]
    refine ⟨q, path, next, mem, clear, .inr ⟨?_, fun h => bad.1 h.1, bad.2⟩⟩
    simp only [decodeClear, if_pos bad.1]

end Discv5.PacketDecode.RISCV64
