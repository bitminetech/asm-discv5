import ImportedProofs.Discv5PacketDecode.RISCV64.SizeGuard
import ImportedProofs.Discv5PacketDecode.RISCV64.Return
import ImportedProofs.Discv5PacketDecode.RISCV64.ReadCarry

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (sameExec TranslatedMemory PeerPlatform PeerWrite VirtualState)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open EthLibPacket.Networking.Discv5 (NodeId MIN_PACKET_SIZE MAX_PACKET_SIZE)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def lengthSites (linked : LinkedImage) (count : Nat) : List Site :=
  prologue linked ++ guardSites count

def afterLength (linked : LinkedImage) (s : CPU) (count : Nat) : CPU :=
  guarded (setupState linked s) count

theorem length_stage {linked : LinkedImage} {s : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked s packet node) :
    let count := packet.bytes.size
    let out := afterLength linked s count
    LogicalLocalPath linked (linkedAddress linked) s (lengthSites linked count) out ∧
    out.pc = (if 63 ≤ count ∧ count ≤ 1280 then linkedAddress linked + 56#64
      else linkedAddress linked + 540#64) ∧
    out.mem = saveMemory s ∧ out.reg 2 = frameBase s ∧
    out.reg 9 = s.reg 10 ∧ out.reg 18 = s.reg 11 ∧ out.reg 19 = s.reg 12 ∧
    (out.reg 21).toNat = count := by
  let first := setup_executed entry
  obtain ⟨pc, stack, input, key, header, limit, _, mem⟩ := setup_shape linked s
  have atGuard := pc.trans (congrArg (· + 44#64) entry.pc)
  obtain ⟨guard, afterPC, afterMemory, registers⟩ := guard_bounds atGuard limit
    (setup_count entry) (setup_loaded entry)
    ((sameExec first.permissions _ _).trans entry.wrapperExec)
  exact ⟨first.append guard, afterPC, afterMemory.trans mem,
    (registers 2 (by decide)).trans stack, (registers 9 (by decide)).trans input,
    (registers 18 (by decide)).trans key, (registers 19 (by decide)).trans header,
    (congrArg BitVec.toNat (registers 21 (by decide))).trans (setup_count entry)⟩

def invalidLengthSites (linked : LinkedImage) (count : Nat) : List Site :=
  lengthSites linked count ++ [invalidSite] ++ restoreSites ++ [returnSite]

def invalidLengthResult (linked : LinkedImage) (s : CPU) (count : Nat) : CPU :=
  (⟨.ret, 2⟩ : Instruction).step (restoreFrame (invalidStatus (afterLength linked s count)))

theorem invalid_length {linked : LinkedImage} {s : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked s packet node)
    (rejected : ¬ (63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280)) :
    let count := packet.bytes.size
    let out := invalidLengthResult linked s count
    LogicalLocalPath linked (linkedAddress linked) s (invalidLengthSites linked count) out ∧
    out.pc = s.reg 1 ∧ out.reg 2 = s.reg 2 ∧ out.reg 10 = 6#64 ∧
    (∀ r ∈ saveRegisters, out.reg r = s.reg r) ∧ out.mem = saveMemory s ∧
    reference node packet.bytes = none := by
  let entered := afterLength linked s packet.bytes.size
  obtain ⟨path, atInvalid, memory, frame, _, _, _, _⟩ := length_stage entry
  have loaded : WrapperLoaded linked (linkedAddress linked) entered.mem := by
    rw [show entered.mem = saveMemory s from memory, ← (setup_shape linked s).2.2.2.2.2.2.2]
    exact setup_loaded entry
  have execute := (sameExec path.permissions _ _).trans entry.wrapperExec
  have invalid := invalid_executed (atInvalid.trans (if_neg rejected)) loaded execute
  obtain ⟨status, atRestore, value, still⟩ := invalid
  have statusFrame : (invalidStatus entered).reg 2 = frameBase s := by
    simpa (config := {decide := true}) [invalidStatus, Instruction.step, reg_put, reg_advance] using frame
  have throughStatus := path.append status
  have restoreLoaded : WrapperLoaded linked (linkedAddress linked) (invalidStatus entered).mem := still.symm ▸ loaded
  have restoreExec := (sameExec throughStatus.permissions _ _).trans entry.wrapperExec
  have read := throughStatus.read_carry
  obtain ⟨restore, atReturn⟩ := restore_executed atRestore restoreLoaded restoreExec
    (restore_permitted entry statusFrame (fun p present =>
      read p 1 (entry.stackAccess.bytes p (saved_inside_stack entry present))))
  have words := saved_words s (invalidStatus entered).mem
    (fun p _ => congrArg (fun mem : Memory => mem.cells p) (still.trans memory)) (savedValid entry)
  obtain ⟨ret, stack, result, saved, restoreMem⟩ :=
    restored_return (invalidStatus entered) s statusFrame words entry.linkAligned
  have memoryAtReturn := (restore_shape (invalidStatus entered) s statusFrame words).2.2.2
  have returnPath := return_executed atReturn (memoryAtReturn.symm ▸ restoreLoaded)
    (memoryAtReturn.symm ▸ restoreExec)
  have fail : packet.bytes.size < MIN_PACKET_SIZE ∨ MAX_PACKET_SIZE < packet.bytes.size := by
    change packet.bytes.size < 63 ∨ 1280 < packet.bytes.size
    omega
  refine ⟨((throughStatus.append restore).append returnPath), ret, stack, result.trans value,
    saved, restoreMem.trans (still.trans memory), ?_⟩
  simp only [reference, if_pos fail]

theorem invalid_length_scheduled {linked : LinkedImage} {s : CPU} {packet : ByteList} {node : NodeId}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    (entry : Entry linked s packet node)
    (rejected : ¬ (63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280))
    (platform : PeerPlatform layout ordinary m s) (view : VirtualState layout m s)
    (peers : List (Option (PeerWrite layout ordinary)))
    (ticks : peers.length = (invalidLengthSites linked packet.bytes.size).length) :
    let code := invalidLengthSites linked packet.bytes.size
    let out := invalidLengthResult linked s packet.bytes.size
    ∃ final, ScheduledLocal layout ordinary linked (linkedAddress linked) m peers code
      (wrapperObservations s code) final ∧ VirtualState layout final out ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      out.pc = s.reg 1 ∧ out.reg 2 = s.reg 2 ∧ out.reg 10 = 6#64 ∧
      (∀ r ∈ saveRegisters, out.reg r = s.reg r) ∧
      (∀ p, ¬ (savedBuffer s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      reference node packet.bytes = none := by
  obtain ⟨run, returned, stack, result, saved, memory, referenceResult⟩ := invalid_length entry rejected
  obtain ⟨final, scheduled, projected, fixed, outside⟩ := run.scheduled platform view
    (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) peers ticks
  exact ⟨final, scheduled, projected, fixed, outside, returned, stack, result, saved,
    fun p apart => (congrArg (fun mem : Memory => mem.cells p) memory).trans (saveMemory_outside entry p apart),
    referenceResult⟩

end Discv5.PacketDecode.RISCV64
