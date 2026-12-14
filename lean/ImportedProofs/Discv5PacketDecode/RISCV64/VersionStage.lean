import ImportedProofs.Discv5PacketDecode.RISCV64.ProtocolStage
import ImportedProofs.Discv5PacketDecode.RISCV64.Version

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

variable {plain : List UInt8}

theorem version_matches (enough : 8 ≤ plain.length) (bytes : Bytes s.mem (clearBase initial) plain) :
    staticBE16 s (clearBase initial + 6#64) = 0#64 ↔ (plain.drop 6).take 2 = [0, 0] := by
  have l6 : 6 < plain.length := by omega
  have l7 : 7 < plain.length := by omega
  have pair : (plain.drop 6).take 2 = [plain[6], plain[7]] := by
    apply List.ext_get (by simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega)
    intro i _ right
    have index : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at right; omega
    rcases index with rfl | rfl <;> simp [List.getElem_take, List.getElem_drop]
  have hi : s.mem.read8 (clearBase initial + 6#64) = plain[6].toBitVec := bytes 6 l6
  have lo : s.mem.read8 (clearBase initial + 7#64) = plain[7].toBitVec := bytes 7 l7
  rw [staticBE16_zero, BitVec.add_assoc, show (6#64 : Addr) + 1#64 = 7#64 from rfl, hi, lo, pair]
  have zero (x : UInt8) : x.toBitVec = 0#8 ↔ x = 0 := UInt8.toBitVec_inj
  simp [zero]

theorem version_stable (s : CPU) (r : Reg) (n5 : r ≠ 5) (n6 : r ≠ 6) :
    (rejectZeroVersion (loadVersion s)).reg r = s.reg r := by
  have branch (t : CPU) : (rejectZeroVersion t).reg r = t.reg r := by
    simp only [rejectZeroVersion, Instruction.step]
    split <;> rfl
  rw [branch]
  by_cases z : r = 0
  · subst r; rfl
  simp only [loadVersion, staticBE16Instructions, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, reg_put, reg_advance, if_neg z, if_neg n5, if_neg n6]

theorem version_stage (entry : Entry linked initial packet node)
    (live : Live linked initial packet s) (pc : s.pc = linkedAddress linked + 196#64)
    (clear : s.reg 22 = clearBase initial)
    (bytes : Bytes s.mem (clearBase initial) plain) (size : 8 ≤ plain.length) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s (versionSites ++ [versionBranchSite]) out ∧
      Live linked initial packet out ∧ out.mem = s.mem ∧ out.reg 22 = clearBase initial ∧
      (((plain.drop 6).take 2 ≠ [0, 0] ∧ out.pc = linkedAddress linked + 214#64) ∨
       ((plain.drop 6).take 2 = [0, 0] ∧ out.pc = linkedAddress linked + 540#64)) := by
  obtain ⟨path, result, mem⟩ := load_version_executed pc (live.loaded entry)
    ((sameExec live.rights _ _).trans entry.wrapperExec)
    (by rw [clear]; exact byte_granted (s := s) (clear_read (i := 6) entry live (by decide)))
    (by rw [clear]; exact byte_granted (s := s) (clear_read (i := 7) entry live (by decide)))
  have keep := version_stable s
  generalize rejectZeroVersion (loadVersion s) = q at path result mem keep
  refine ⟨_, path, ?_, mem, (keep 22 (by decide) (by decide)).trans clear, ?_⟩
  · apply live.readonly mem
    all_goals apply keep <;> decide
  · rw [clear] at result
    split at result
    next zero => exact .inr ⟨(version_matches size bytes).mp zero, result⟩
    next nz => exact .inl ⟨fun h => nz ((version_matches size bytes).mpr h), result⟩

end Discv5.PacketDecode.RISCV64
