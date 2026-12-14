import ImportedProofs.Discv5PacketDecode.RISCV64.StaticStage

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

structure Returned (initial before out : CPU) (status : BitVec 64) : Prop where
  pc : out.pc = initial.reg 1
  stack : out.reg 2 = initial.reg 2
  result : out.reg 10 = status
  saved : ∀ r ∈ saveRegisters, out.reg r = initial.reg r
  memory : out.mem = before.mem

theorem live_return {sites : List Site} {value : BitVec 64}
    (entry : Entry linked initial packet node) (live : Live linked initial packet s)
    (body : LogicalLocalPath linked (linkedAddress linked) s sites t)
    (pc : t.pc = linkedAddress linked + 542#64)
    (status : t.reg 10 = value) (mem : t.mem = s.mem) (stack : t.reg 2 = s.reg 2) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s (sites ++ restoreSites ++ [returnSite]) out ∧
      Returned initial s out value := by
  have loaded : WrapperLoaded linked (linkedAddress linked) t.mem := by rw [mem]; exact live.loaded entry
  have exec := (sameExec body.permissions _ _).trans ((sameExec live.rights _ _).trans entry.wrapperExec)
  have frame := stack.trans live.stack
  obtain ⟨restore, atReturn⟩ := restore_executed pc loaded exec
    (restore_permitted entry frame (fun p present => body.read_carry p 1
      (live.reads p 1 (entry.stackAccess.bytes p (saved_inside_stack entry present)))))
  have words := saved_words_bytes initial t.mem (by rw [mem]; exact live.saves) (savedValid entry)
  obtain ⟨ret, sp, result, saved, restoreMem⟩ := restored_return t initial frame words entry.linkAligned
  have memoryAtReturn := (restore_shape t initial frame words).2.2.2
  have returnPath := return_executed atReturn (memoryAtReturn.symm ▸ loaded)
    (memoryAtReturn.symm ▸ exec)
  exact ⟨_, (body.append restore).append returnPath,
    ret, sp, result.trans status, saved, restoreMem.trans mem⟩

theorem reject_return (entry : Entry linked initial packet node) (live : Live linked initial packet s)
    (pc : s.pc = linkedAddress linked + 540#64) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s
      ([invalidSite] ++ restoreSites ++ [returnSite]) out ∧
      Returned initial s out 6#64 := by
  obtain ⟨path, atRestore, value, mem⟩ := invalid_executed pc (live.loaded entry)
    ((sameExec live.rights _ _).trans entry.wrapperExec)
  exact live_return entry live path atRestore value mem
    (by simp (config := {decide := true}) [invalidStatus, Instruction.step, reg_put, reg_advance])

theorem accept_return (entry : Entry linked initial packet node) (live : Live linked initial packet s)
    (pc : s.pc = linkedAddress linked + 536#64) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s
      ([successSite, successJumpSite] ++ restoreSites ++ [returnSite]) out ∧
      Returned initial s out 0#64 := by
  obtain ⟨path, atRestore, value, mem⟩ := success_executed pc (live.loaded entry)
    ((sameExec live.rights _ _).trans entry.wrapperExec)
  exact live_return entry live path atRestore value mem
    (by
      change ((s.advance 2).put 10 (s.reg 0 + 0)).reg 2 = _
      simp (config := {decide := true}) [reg_put, reg_advance])

end Discv5.PacketDecode.RISCV64
