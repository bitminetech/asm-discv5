import ImportedProofs.Discv5ENRDecode.ARM64PowLoopAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  saveCode restoreCode save_code_events restore_code_events)
open Crypto.Secp256k1.ModPow.ARM64 (address)
open Crypto.Poly1305.ARM64 (run_append)

set_option maxRecDepth 14000

theorem pointFrameEntryReady {initial : State} {setup : List Instr}
    (align : initial.spAligned = true) (frameAlign : (initial.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, initial.mem.canWrite (initial.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readFree : setup.all wrapperNoRead = true)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) :
    let events := decodedEvents (saveCode 96#64 ++ setup) initial
    ReplayReady paint known (events.map observationAccesses) ∧
    ∀ ev ∈ frameEnterEvents initial.pc initial.sp 96#64, ev ∈ events := by
  change ReplayReady paint known ((decodedEvents (saveCode 96#64 ++ setup) initial).map observationAccesses) ∧ _
  rw [decodedEvents_append, save_code_events _ _ align frameAlign writes, List.map_append, replayReady_append]
  exact ⟨⟨keccakReadyNoReads (armFrameEnterNoReads _ _ _),
    keccakReadyNoReads (wrapperNoRead_events readFree _)⟩, fun _ mem => List.mem_append_left _ mem⟩

theorem pointFrameLeaveReady {initial current : State} {pop : Instr} {before : List InstructionObservation}
    (addressOnly : wrapperNoRead pop = true)
    (sp : (runDecoded [pop] current).sp = initial.sp - 96#64)
    (align : (runDecoded [pop] current).spAligned = true)
    (reads : ∀ i : Fin 12, (runDecoded [pop] current).mem.canRead
      ((runDecoded [pop] current).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (spills : ∀ ev ∈ frameEnterEvents initial.pc initial.sp 96#64, ev ∈ before)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) :
    ReplayReady paint (replayWritten known (before.map observationAccesses))
      ((decodedEvents ([pop] ++ restoreCode 96#64) current).map observationAccesses) := by
  let popped := runDecoded [pop] current
  rw [decodedEvents_append, restore_code_events _ _ align reads, ← show popped = runDecoded [pop] current from rfl, sp]
  apply keccakReadyWithReads
  intro event member a read _
  rcases List.mem_append.mp member with before | restored
  · change event ∈ [instructionObservation pop current] at before
    obtain rfl := List.mem_singleton.mp before
    rw [wrapperNoRead_instruction addressOnly] at read
    exact nomatch read
  · obtain ⟨prior, written, contains⟩ := armFrameReturnReads _ _ _ _ _ event restored a read
    exact replayWritten_iff.mpr (.inr ⟨observationAccesses prior, List.mem_map_of_mem (spills prior written), contains⟩)

end Discv5.ENRDecode.ARM64
