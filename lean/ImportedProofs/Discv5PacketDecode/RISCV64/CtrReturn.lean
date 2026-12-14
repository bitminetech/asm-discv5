import ImportedProofs.Discv5PacketDecode.RISCV64.CtrFrame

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
variable {tick : Nat} {setup peers : List (Option (PeerWrite layout ordinary))}
  {peer : Option (PeerWrite layout ordinary)} {before ready final : RegisterMachine}
  {ops : List instruction} {out : CPU}

local notation "Cipher" => MaskCipher layout ordinary linked initial packet node iv s t
  start m tick setup peer peers before ready final ops out

open Crypto.HMACSHA256.RISCV64 (frameSlot)

theorem MaskCipher.keep (run : Cipher) (r : Reg) (i : Fin 13)
    (saved : (frameSlot i.val).register = r) (other : r ≠ 1#5) : out.reg r = t.reg r := by
  have value := run.result.registers i
  rw [saved] at value
  exact value.trans (entered_reg linked ctrSite t r other)

theorem MaskCipher.live (entry : Entry linked initial packet node)
    (args : CtrSetup linked initial packet node iv s t) (run : Cipher) :
    Live linked initial packet (restoreRights (ctrEntered linked t) out) := by
  have regs := ctr_entered_regs (linked := linked) args.registers
  have stable (a : Addr) (away : ¬Temp initial a) : out.mem.read8 a = t.mem.read8 a :=
    run.frame a (fun h => away (ctr_writes_temp entry regs h))
  have keep := args.live
  refine ⟨run.rights, keep.reads.trans (restore_reads (ctrEntered linked t) out),
    ?_, ?_, run.result.stack.trans regs.stack, (run.keep 18 3 rfl (by decide)).trans keep.node,
    (run.keep 19 4 rfl (by decide)).trans keep.header, (run.keep 20 5 rfl (by decide)).trans keep.payload,
    (congrArg BitVec.toNat (run.keep 21 6 rfl (by decide))).trans keep.length⟩
  · intro a h
    exact (stable a (fun hit => entry.exclusive _ (.inr hit.1) h)).trans (keep.shared a h)
  · intro a h
    exact (stable a (fun hit => hit.2 h)).trans (keep.saves a h)

theorem MaskCipher.header (entry : Entry linked initial packet node)
    (args : CtrSetup linked initial packet node iv s t) (run : Cipher) :
    Bytes (restoreRights (ctrEntered linked t) out).mem (initial.reg 12) iv.toList := by
  intro i within
  have fit : i < 16 := by simpa using within
  have held := caller_region_contains_offset (headerBuffer initial) entry.headerAccess.valid i
    (by change i < 1064; omega)
  have clear := args.ivBytes ⟨i, fit⟩
  change t.mem.read8 (atByte (t.reg 11) i) = _ at clear
  rw [args.registers.counter] at clear
  have stable := run.frame (initial.reg 12 + BitVec.ofNat 64 i)
    (fun h => entry.headerStack _ ⟨held, (ctr_writes_temp entry (ctr_entered_regs args.registers) h).1⟩)
  apply Eq.trans stable
  simpa [atByte] using clear

theorem MaskCipher.decoded (args : CtrSetup linked initial packet node iv s t) (run : Cipher) :
    EncodedByteList (restoreRights (ctrEntered linked t) out).mem (frameBase initial + 632#64)
      (maskOutputValue packet.bytes node iv) := by
  rw [← args.registers.output]
  exact run.data

end Discv5.PacketDecode.RISCV64
