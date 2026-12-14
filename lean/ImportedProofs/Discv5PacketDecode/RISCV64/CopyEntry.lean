import ImportedProofs.Discv5PacketDecode.RISCV64.CopySpace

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

open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (codeRegion output pointer sourcePointer)
open Discv5.LoadBE.RISCV64 (textRegion byteLoan)
variable {offset n : Nat} {src dst : Addr}

open Discv5.Copy.RISCV64 (count)

theorem copy_entry (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (space : CopySpace linked initial packet src dst n)
    (here : offset ∈ copySites)
    (shared : ∀ a, (scope linked initial packet.size).shared a → s.mem.read8 a = initial.mem.read8 a)
    (stack : s.reg 2 = frameBase initial)
    (source : s.reg 11 = src) (target : s.reg 10 = dst) (length : (s.reg 12).toNat = n)
    (pc : s.pc = copyAddress linked) (link : s.reg 1 = resumePC linked offset)
    (view : VirtualState layout m s)
    (system : SystemRegistersAgree start m) (frame : RAMFrame ordinary start m) :
    Discv5.Copy.RISCV64.Entry placement (copyAddress linked) m := by
  have r2 : m.regs.get? .x2 = some (s.reg 2) := by
    simpa only [Option.map_id] using (show (m.regs.get? .x2).map id = _ from view.regs.gprs 2)
  have r10 : m.regs.get? .x10 = some (s.reg 10) := by
    simpa only [Option.map_id] using (show (m.regs.get? .x10).map id = _ from view.regs.gprs 10)
  have r11 : m.regs.get? .x11 = some (s.reg 11) := by
    simpa only [Option.map_id] using (show (m.regs.get? .x11).map id = _ from view.regs.gprs 11)
  have r12 : m.regs.get? .x12 = some (s.reg 12) := by
    simpa only [Option.map_id] using (show (m.regs.get? .x12).map id = _ from view.regs.gprs 12)
  have r1 : m.regs.get? .x1 = some (s.reg 1) := by
    simpa only [Option.map_id] using (show (m.regs.get? .x1).map id = _ from view.regs.gprs 1)
  obtain ⟨input, out⟩ := copy_spans view source target length
  have ret := (Discv5.Random.RISCV64.native_copy_registers view).2.2.2.trans link
  obtain ⟨even, outside, _⟩ := copy_continuation here linked
  refine ⟨env.copy_loaded view shared, view.regs.pc.trans (congrArg some pc), ?_, ?_, ?_, ?_,
    (copy_extent linked).1, ?_, ?_, ?_, ?_, (copy_extent linked).2,
    ⟨_, r2.trans (congrArg some stack), frame_aligned entry⟩, ?_, ?_, ?_, ?_⟩
  · simp only [pointer, r10, Option.getD_some]
  · simp only [sourcePointer, r11, Option.getD_some]
  · simp only [count, r12, Option.getD_some]
  · simp only [Discv5.Copy.RISCV64.link, r1, Option.getD_some]
  · rw [input]; exact space.input
  · rw [input, out]; exact space.apart
  · rw [out]; exact space.output
  · rw [out]
    intro a code cell
    exact entry.exclusive a (space.target a cell) (.inr (.inr (.inr (.inr (.inr (.inl code))))))
  · rw [ret]; exact even
  · rw [ret]; exact env.continuation offset here
  · rw [ret]; exact outside
  · rw [input, out]; exact env.ram _ system frame _ _ _ space

end Discv5.PacketDecode.RISCV64
