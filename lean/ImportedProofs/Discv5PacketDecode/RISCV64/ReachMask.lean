import ImportedProofs.Discv5PacketDecode.RISCV64.ReachIV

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

open Discv5.ChallengeNew.RISCV64 (NativePrefix ScopedPrefix peer_native_effects history_footprint)

variable {log : Script}
variable {plan : Timeline layout ordinary} {tick : Nat} {stop : Addr}
  {last final : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))} {ops : List instruction} {sites' : List Site}


theorem reach_mask (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (large : 16 ≤ packet.bytes.size) (before : Reached plan linked initial packet start s log)
    (live : Live linked initial packet s) (pc : s.pc = resumePC linked 68)
    (encoded : EncodedByteList s.mem (initial.reg 10) packet)
    (vector : Bytes s.mem (initial.reg 12) (packetIV packet.bytes large).toList) :
    ∃ out, Reached plan linked initial packet start out (maskScript linked (places initial) packet log) ∧
      Live linked initial packet out ∧ out.pc = resumePC linked 138 ∧
      EncodedByteList out.mem (frameBase initial + 112#64) (maskInputValue packet.bytes) ∧
      out.mem.read64 (frameBase initial + 632#64) = 520#64 ∧
      Bytes out.mem (initial.reg 12) (packetIV packet.bytes large).toList := by
  obtain ⟨localPath, called, dst, src, n, count, bytes, _, _⟩ :=
    mask_pre_copy entry large pc (live.loaded entry) live.rights live.length live.stack live.payload encoded
  have setup := live.extend entry (mask_setup_frame entry live large pc)
  have finish : ∀ {ready final : RegisterMachine} {out : CPU},
      CopyResult (copyProfile linked) layout ordinary (maskChild linked s packet.bytes.size) out ready final →
      (∀ a, out.mem.rawPerm a = (maskPreCopy s packet.bytes.size).mem.rawPerm a) →
      Live linked initial packet out ∧
      EncodedByteList out.mem (frameBase initial + 112#64) (maskInputValue packet.bytes) ∧
      out.mem.read64 (frameBase initial + 632#64) = 520#64 ∧
      Bytes out.mem (initial.reg 12) (packetIV packet.bytes large).toList := by
    intro ready final out copy raw
    obtain ⟨next, iv⟩ := mask_live entry live large pc encoded vector copy raw
    obtain ⟨input, capacity⟩ := mask_descriptor_result (packet := packet) (s := s)
      live.stack count bytes n copy
    exact ⟨next, input, capacity, iv⟩
  dsimp only [maskChild] at finish
  generalize maskPreCopy s packet.bytes.size = q at localPath called dst src n setup finish
  have args := before.block entry env live.rights localPath live.atFrame (checked_mask _ _)
  obtain ⟨_, _, out, path, copy, raw, back, _⟩ := args.copy entry env (mask_space entry large)
    (offset := 138) (by decide) setup.shared setup.stack src dst n setup.rights called (setup.loaded entry)
  have result := finish copy raw
  exact ⟨out, path, result.1, back, result.2⟩

end Discv5.PacketDecode.RISCV64
