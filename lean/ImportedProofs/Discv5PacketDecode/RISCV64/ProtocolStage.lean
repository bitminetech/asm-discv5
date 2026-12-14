import ImportedProofs.Discv5PacketDecode.RISCV64.ProtocolCheck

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

open EthLibPacket.Networking.Discv5 (PROTOCOL_ID)

theorem Live.protocol_args (live : Live linked initial packet s) :
    Live linked initial packet (protocolArgs s) := by
  apply live.readonly (protocol_args_shape s).2.2.2
  all_goals
    simp only [protocolArgs, protocolInstructions, run, List.foldl_cons, List.foldl_nil,
      Instruction.step, reg_put, reg_advance]
    simp (config := {decide := true})

def compareTest (plain : List UInt8) (j : Nat) := decide (plain[j]? = PROTOCOL_ID[j]?)

def protocolSites (linked : LinkedImage) (plain : List UInt8) :=
  protocolPrelude linked ++ scanSites linked (compareTest plain) 0 5

theorem protocol_stage {plain : List UInt8} (entry : Entry linked initial packet node)
    (live : Live linked initial packet s) (pc : s.pc = resumePC linked ctrSite)
    (bytes : Bytes s.mem (clearBase initial) plain) (size : 6 ≤ plain.length) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s (protocolSites linked plain) out ∧
      Live linked initial packet out ∧ out.mem = s.mem ∧ out.reg 22 = clearBase initial ∧
      ((plain.take 6 = PROTOCOL_ID ∧ out.pc = linkedAddress linked + 196#64) ∨
       (plain.take 6 ≠ PROTOCOL_ID ∧ out.pc = linkedAddress linked + 540#64)) := by
  have start : s.pc = linkedAddress linked + 154#64 := by
    rw [pc, resumePC, callPC, BitVec.add_assoc]
    rfl
  obtain ⟨prep, next⟩ := protocol_args_executed (s := s) (linked := linked) start (live.loaded entry)
    ((sameExec live.rights _ _).trans entry.wrapperExec)
  have before := live.protocol_args
  have literal := literal_from_pc start
  obtain ⟨data, _, index, memory⟩ := protocol_args_shape s
  generalize protocolArgs s = q at prep next before literal data index memory
  rw [live.stack] at data
  change q.reg 22 = clearBase initial at data
  have matchBytes : Bytes q.mem (clearBase initial) plain := by rw [memory]; exact bytes
  obtain ⟨out, path, keep, result⟩ :=
    protocol_loop (linked := linked) (s := q) (i := 0) (remaining := 5) (by decide) next index
      (before.loaded entry) ((sameExec before.rights _ _).trans entry.wrapperExec)
      (by
        intro j _ hj
        rw [data, literal]
        exact ⟨byte_granted (s := q) (clear_read entry before (by omega)),
          byte_granted (s := q) (before.protocol entry hj).2⟩)
      (compareTest plain) (by
        intro j _ hj
        have hp : j < PROTOCOL_ID.length := hj
        simp only [compareTest, data, literal, List.getElem?_eq_getElem (show j < plain.length by omega),
          List.getElem?_eq_getElem hp, Option.some.injEq]
        apply decide_eq_decide.mpr
        unfold protocolEqual
        rw [matchBytes j (by omega), (before.protocol entry hj).1]
        exact UInt8.toBitVec_inj.symm)
  rw [data, literal, protocol_matches entry before matchBytes size] at result
  refine ⟨out, prep.append path, ?_, keep.1.trans memory,
    (keep.2 22 (by decide) (by decide) (by decide) (by decide)).trans data, result⟩
  apply before.readonly keep.1
  all_goals apply keep.2 <;> decide

end Discv5.PacketDecode.RISCV64
