import ImportedProofs.Discv5PacketDecode.RISCV64.CipherVisible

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

variable {plan : Timeline layout ordinary} {tick : Nat} {stop : Addr}
  {last final : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))} {ops : List instruction} {sites' : List Site}

variable {trace : List Observation} {more : List instruction} {u : CPU}

set_option maxHeartbeats 2000000

theorem CtrSetup.visible (entry : Entry linked initial packet node)
    (args : CtrSetup linked initial packet node iv s t) :
    CipherVisible linked (places initial) packet node (maskModel linked t) := by
  let q := ctrEntered linked t
  have regs := ctr_entered_regs (linked := linked) args.registers
  have inputAddress : q.reg 12 = t.reg 12 := entered_reg _ _ _ 12 (by decide)
  have outputAddress : q.reg 13#5 = t.reg 13#5 := entered_reg _ _ _ 13 (by decide)
  have keyAddress : q.reg 10#5 = t.reg 10#5 := entered_reg _ _ _ 10 (by decide)
  have input : EncodedByteList q.mem (q.reg 12) (maskInputValue packet.bytes) := by
    rw [inputAddress]
    exact args.input
  have room : wrapperOutputCapacity q = 520#64 := by
    change t.mem.read64 (q.reg 13#5) = _
    rw [outputAddress]
    exact args.output
  have desc := ctr_mask_descriptors input room
  have key : ∀ i : Fin 16, q.mem.read8 (atByte (q.reg 10#5) i.val) = (maskingKey node)[i].toBitVec := by
    simpa only [keyAddress] using args.key
  have pc : (maskModel linked t).pc = wrapperPC (ctrAddress linked) 0 := by
    change (ctrEntered linked t).pc = _
    rw [ctr_entered_pc]
    cases linked <;> decide +kernel
  refine ⟨pc, regs.stack, regs.key, regs.counter, regs.input, regs.output,
    ⟨desc.offset, desc.count, desc.outputCapacity, desc.payloadFits⟩, key, ctr_mask_input (q := q) input, ?_⟩
  have regions := ctr_ready_regions entry regs
    (ctr_readable_of_entry entry args.live.reads args.live.rights) desc
  obtain ⟨code, literals, exec⟩ := args.live.ctr entry
  have constants := (ctr_checked_views (q := q) code literals exec entry.constAccess.valid).2.1
  exact wrapper_success_access_of_regions _ _ regions _ pc (ctr_base_aligned linked)
    (ctr_payload_room (q := q) desc) key constants

end Discv5.PacketDecode.RISCV64
