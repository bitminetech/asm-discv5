import ImportedProofs.Discv5PacketDecode.RISCV64.CtrCarry
import ImportedProofs.Discv5PacketDecode.RISCV64.MaskFrame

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

structure CtrSetup (linked : LinkedImage) (initial : CPU) (packet : ByteList) (node : NodeId)
    (iv : Block) (s t : CPU) : Prop where
  path : LogicalLocalPath linked (linkedAddress linked) s (ctrArgsSites linked) t
  call : t.pc = callPC linked ctrSite
  live : Live linked initial packet t
  registers : CtrRegisters initial t
  input : EncodedByteList t.mem (t.reg 12) (maskInputValue packet.bytes)
  output : wrapperOutputCapacity t = 520#64
  ivBytes : ∀ j : Fin 16, t.mem.read8 (atByte (t.reg 11#5) j.val) = iv[j].toBitVec
  key : ∀ j : Fin 16, t.mem.read8 (atByte (t.reg 10#5) j.val) = (maskingKey node)[j].toBitVec

theorem ctr_fixed (s : CPU) :
    (ctrArgs s).reg 18 = s.reg 18 ∧ (ctrArgs s).reg 19 = s.reg 19 ∧
    (ctrArgs s).reg 20 = s.reg 20 ∧ (ctrArgs s).reg 21 = s.reg 21 := by
  simp only [ctrArgs, ctrInstructions, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_put, reg_advance]
  simp (config := {decide := true})

theorem ctr_setup (entry : Entry linked initial packet node)
    (live : Live linked initial packet s) (pc : s.pc = resumePC linked 138)
    (input : EncodedByteList s.mem (frameBase initial + 112#64) (maskInputValue packet.bytes))
    (capacity : s.mem.read64 (frameBase initial + 632#64) = 520#64)
    (counter : Bytes s.mem (initial.reg 12) iv.toList) :
    CtrSetup linked initial packet node iv s (ctrArgs s) := by
  have start : s.pc = linkedAddress linked + 142#64 := by
    rw [pc, resumePC, callPC, BitVec.add_assoc]
    rfl
  obtain ⟨path, called⟩ := ctr_args_executed (s := s) (linked := linked) start
    (live.loaded entry) ((sameExec live.rights _ _).trans entry.wrapperExec)
  have regs := ctr_args_registers live.stack live.node live.header
  obtain ⟨_, _, _, _, sp, mem⟩ := ctr_args_shape s
  obtain ⟨key, header, data, n⟩ := ctr_fixed s
  generalize ctrArgs s = q at path called regs sp mem key header data n ⊢
  have later := live.extend entry (t := q) ⟨path.permissions, path.read_carry,
    fun a _ => by rw [mem], fun a _ => by rw [mem], sp, key, header, data, n⟩
  refine ⟨path, called, later, regs, ?_, ?_, ?_, ?_⟩
  · rw [mem, regs.input]
    exact input
  · change q.mem.read64 (q.reg 13) = _
    rw [mem, regs.output]
    exact capacity
  · intro j
    change q.mem.read8 (atByte (q.reg 11) j.val) = _
    rw [mem, regs.counter]
    simpa [atByte] using counter j.val (by simp)
  · intro j
    change q.mem.read8 (atByte (q.reg 10) j.val) = _
    rw [regs.key]
    exact later.key entry j

end Discv5.PacketDecode.RISCV64
