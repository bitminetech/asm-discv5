import ImportedProofs.Discv5ENRDecode.ARM64DecompressReplay
import ImportedProofs.Discv5ENRDecode.ARM64FrameAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  saveCode restoreCode save_code_events restore_code_events)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1Decompress.ARM64
  (Entry ExitAccess entry setup liftCall leave rejectGate popped pop_effect
    hasLiftTrace hasDispatchTrace hasRejectedTrace hasAcceptedTrace hasAffineTrace
    prepareAffine affineBranch affinePrefixEvents loadCoordinate storeCoordinate publish publish_pieces
    Coordinate PublicationAccess publish_coordinate publication)

private theorem decompressEntryTrace {s : State} (admissible : Entry s) :
    decodedEvents entry s = frameEnterEvents s.pc s.sp 96#64 ++ decodedEvents setup (runDecoded (saveCode 96#64) s) := by
  have access := admissible.saveAccess
  change decodedEvents (saveCode 96#64 ++ setup) s = _
  rw [decodedEvents_append, save_code_events _ _ access.aligned access.frameAligned access.saved]

private theorem decompressEntryNoReads {s : State} (admissible : Entry s) :
    ∀ event ∈ decodedEvents entry s, (observationAccesses event).reads = [] := by
  intro event member
  rw [decompressEntryTrace admissible, List.mem_append] at member
  exact member.elim (armFrameEnterNoReads _ _ _ event)
    (wrapperNoRead_events (ops := setup) (by decide +kernel) _ event)

theorem decompressLiftReady {s out : State} {events : List InstructionObservation}
    (admissible : Entry s) (shape : hasLiftTrace s out events)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (childReady : ∀ child, events =
      (decodedEvents entry s ++ [instructionObservation liftCall (runDecoded entry s)]) ++ child →
      ReplayReady paint
        (replayWritten known ((decodedEvents entry s ++
          [instructionObservation liftCall (runDecoded entry s)]).map observationAccesses))
        (child.map observationAccesses)) :
    ReplayReady paint known (events.map observationAccesses) := by
  obtain ⟨child, trace, _, _⟩ := shape
  have ready := childReady child trace
  rw [trace, List.map_append, replayReady_append]
  refine ⟨keccakReadyNoReads ?_, ready⟩
  intro event listed
  rcases List.mem_append.mp listed with first | call
  · exact decompressEntryNoReads admissible event first
  · obtain rfl := List.mem_singleton.mp call
    exact wrapperNoRead_instruction (op := liftCall) (by decide) _

theorem decompressRestoreReady {s atExit : State} {before : List InstructionObservation}
    (admissible : Entry s) (sp : atExit.sp = s.sp - 256#64) (exit : ExitAccess atExit)
    (saved : ∀ event ∈ decodedEvents entry s, event ∈ before)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) :
    ReplayReady paint (replayWritten known (before.map observationAccesses))
      ((decodedEvents leave atExit).map observationAccesses) := by
  have poppedSP : (popped atExit).sp = s.sp - 96#64 := by unfold popped; change atExit.sp + 160#64 = _; rw [sp]; bv_omega
  have align : (popped atExit).spAligned = true := beq_iff_eq.mpr exit.aligned
  have read (i : Fin 12) : (popped atExit).mem.canRead ((popped atExit).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    exit.readable i
  have exitTrace : decodedEvents leave atExit = [instructionObservation (address .sp .sp 160) atExit] ++
      frameReturnEvents (popped atExit).pc (s.sp - 96#64) 96#64
        ((popped atExit).mem.read64 ((popped atExit).sp + 8#64)) := by
    rw [show leave = [address .sp .sp 160] ++ restoreCode 96#64 from rfl, decodedEvents_append,
      pop_effect, restore_code_events _ _ align read, ← poppedSP]
    rfl
  apply keccakReadyWithReads
  intro event member a observed _
  rw [exitTrace, List.mem_append, List.mem_singleton] at member
  rcases member with rfl | restored
  · exact nomatch observed
  · obtain ⟨prior, stored, covered⟩ := armFrameReturnReads _ _ _ _ _ event restored a observed
    have entryStore : prior ∈ decodedEvents entry s := by
      rw [decompressEntryTrace admissible]
      exact List.mem_append_left _ stored
    exact replayWritten_iff.mpr (.inr ⟨observationAccesses prior,
      List.mem_map_of_mem (saved prior entryStore), covered⟩)

theorem decompressRejectReady {s out : State} {events : List InstructionObservation}
    (admissible : Entry s) (shape : hasRejectedTrace s out events)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (lift : ∀ lifted liftEvents, hasLiftTrace s lifted liftEvents → lifted.pc = s.pc + 0x34#64 →
      ReplayReady paint known (liftEvents.map observationAccesses)) :
    ReplayReady paint known (events.map observationAccesses) := by
  obtain ⟨atExit, front, dispatch, rfl, _, sp, _, exit, _⟩ := shape
  obtain ⟨beforeGate, lifted, crossed, rfl, _, pc, _, _⟩ := dispatch
  have gate : ReplayReady paint (replayWritten known (lifted.map observationAccesses))
      ([instructionObservation rejectGate beforeGate].map observationAccesses) := by
    apply keccakReadyNoReads
    intro event member
    obtain rfl := List.mem_singleton.mp member
    exact wrapperNoRead_instruction (op := rejectGate) (by decide) _
  rw [List.map_append, replayReady_append]
  refine ⟨?_, decompressRestoreReady admissible sp exit ?_ paint known⟩
  · rw [List.map_append, replayReady_append]
    exact ⟨lift _ _ crossed pc, gate⟩
  · intro event entryEvent
    obtain ⟨child, trace, _, _⟩ := crossed
    rw [trace]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ entryEvent))

set_option linter.unusedSimpArgs false in
private theorem coordinateLoads (s : State) (off : Nat) (exactOffset : off = 96 ∨ off = 128) :
    (decodedEvents (loadCoordinate off) s).flatMap (fun event => (observationAccesses event).reads) =
      (keccakFrameSpan 0 32).map ((s.sp + BitVec.ofNat 64 off) + ·) := by
  let ptr := execute (address .x15 .sp off) s
  let first := execute (.ldp .W64 false .x9 .x10 (.Offset .x15 0)) ptr
  have projected : ptr.readReg64 .x15 = s.sp + BitVec.ofNat 64 off := by
    rcases exactOffset with rfl | rfl <;>
      simp [ptr, execute, address, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
        State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
        Reg.x15, addWithCarry64_add, State.advancePC]
  have retained : first.readReg64 .x15 = ptr.readReg64 .x15 := by
    simp (config := { decide := true }) [first, execute, execInstWithSvc, execLdp, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.advancePC, Reg.x15, Reg.x9, Reg.x10, RegFile.write, RegFile.read]
    split <;> rfl
  simp only [loadCoordinate, decodedEvents, List.flatMap_cons, List.flatMap_nil]
  change (observationAccesses (instructionObservation (address .x15 .sp off) s)).reads ++
    ((observationAccesses (instructionObservation (.ldp .W64 false .x9 .x10 (.Offset .x15 0)) ptr)).reads ++
     ((observationAccesses (instructionObservation (.ldp .W64 false .x11 .x12 (.Offset .x15 16)) first)).reads ++ [])) = _
  simp (config := { decide := true }) [observationAccesses, instructionObservation, dataAccesses, evalAddrMode,
    address, retained, projected, accessBytes, keccakFrameSpan, List.map_map, BitVec.add_assoc]
  rfl

private theorem decompressXStack {s : State} (access : PublicationAccess s) :
    (runDecoded Coordinate.x.code s).sp = s.sp :=
  (publish_coordinate .x s access.x
    (by simpa only [show Coordinate.x.offset = 0#64 from rfl, BitVec.add_zero] using access.low)).stack

private theorem publishReady {s : State} (access : PublicationAccess s)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (coordinates : ∀ i < 64, paint (s.sp + 96#64 + BitVec.ofNat 64 i) = true →
      known (s.sp + 96#64 + BitVec.ofNat 64 i)) :
    ReplayReady paint known ((decodedEvents publish s).map observationAccesses) := by
  apply keccakReadyWithReads
  intro event member a read marked
  have xLoads : ∀ e ∈ decodedEvents (loadCoordinate 96) s,
      ∀ a ∈ (observationAccesses e).reads, paint a = true → known a := by
    intro e included byte observed painted
    have present : byte ∈ (decodedEvents (loadCoordinate 96) s).flatMap
        (fun event => (observationAccesses event).reads) := List.mem_flatMap.mpr ⟨e, included, observed⟩
    rw [coordinateLoads _ _ (.inl rfl)] at present
    obtain ⟨o, listed, rfl⟩ := List.mem_map.mp present
    obtain ⟨k, fits, rfl⟩ := List.mem_map.mp listed
    change paint (s.sp + 96#64 + (0#64 + BitVec.ofNat 64 k)) = true at painted
    change known (s.sp + 96#64 + (0#64 + BitVec.ofNat 64 k))
    rw [BitVec.zero_add] at painted ⊢
    have small := List.mem_range.mp fits
    exact coordinates k (by omega) painted
  let afterX := runDecoded Coordinate.x.code s
  have yLoads : ∀ e ∈ decodedEvents (loadCoordinate 128) afterX,
      ∀ a ∈ (observationAccesses e).reads, paint a = true → known a := by
    intro e included byte observed painted
    have present : byte ∈ (decodedEvents (loadCoordinate 128) afterX).flatMap
        (fun event => (observationAccesses event).reads) := List.mem_flatMap.mpr ⟨e, included, observed⟩
    have sp : afterX.sp = s.sp := decompressXStack access
    rw [coordinateLoads _ _ (.inr rfl), sp] at present
    obtain ⟨o, listed, rfl⟩ := List.mem_map.mp present
    obtain ⟨k, fits, rfl⟩ := List.mem_map.mp listed
    change paint (s.sp + 128#64 + (0#64 + BitVec.ofNat 64 k)) = true at painted
    change known (s.sp + 128#64 + (0#64 + BitVec.ofNat 64 k))
    have small := List.mem_range.mp fits
    rw [BitVec.zero_add] at painted ⊢
    have move : s.sp + 128#64 + BitVec.ofNat 64 k = s.sp + 96#64 + BitVec.ofNat 64 (32 + k) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [BitVec.add_assoc s.sp 96#64]
      rfl
    rw [move] at painted ⊢
    exact coordinates (32 + k) (by omega) painted
  rw [publish_pieces, decodedEvents_append, decodedEvents_append, List.mem_append, List.mem_append] at member
  rcases member with (low | high) | done
  · rw [Coordinate.code, decodedEvents_append, List.mem_append] at low
    rcases low with load | store
    · exact xLoads event load a read marked
    · rw [wrapperNoRead_events (ops := storeCoordinate .x20) (by decide +kernel) _ event store] at read
      exact nomatch read
  · have code : Coordinate.y.code =
        loadCoordinate 128 ++ ([address .x15 .x20 32] ++ storeCoordinate .x15) := by
      simp [Coordinate.code, List.append_assoc]
    rw [code, decodedEvents_append, List.mem_append] at high
    rcases high with load | stores
    · exact yLoads event load a read marked
    · rw [wrapperNoRead_events (ops := [address .x15 .x20 32] ++ storeCoordinate .x15)
        (by decide +kernel) _ event stores] at read
      exact nomatch read
  · rw [wrapperNoRead_events (by decide +kernel) _ event done] at read
    exact nomatch read


theorem decompressAcceptReady {s out : State} {events : List InstructionObservation}
    (admissible : Entry s) (shape : hasAcceptedTrace s out events)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (normalize : ∀ prepared frontTrace, hasAffineTrace s prepared frontTrace →
      prepared.pc = s.pc + 0x44#64 → prepared.status = .Running → prepared.sp = s.sp - 256#64 →
      ReplayReady paint known (frontTrace.map observationAccesses) ∧
      ∀ i < 64, replayWritten known (frontTrace.map observationAccesses)
        (prepared.sp + 96#64 + BitVec.ofNat 64 i)) :
    ReplayReady paint known (events.map observationAccesses) := by
  obtain ⟨prepared, front, affine, rfl, live, pc, sp, _, access, exit, _⟩ := shape
  have finalStack : (runDecoded publish prepared).sp = s.sp - 256#64 :=
    (publication prepared access).stack.trans sp
  obtain ⟨frontReady, available⟩ := normalize prepared front affine pc live sp
  rw [List.map_append, replayReady_append]
  refine ⟨?_, decompressRestoreReady admissible finalStack exit ?_ paint known⟩
  · rw [List.map_append, replayReady_append]
    exact ⟨frontReady, publishReady access paint _ (fun i valid _ => available i valid)⟩
  · intro event entryEvent
    obtain ⟨_, _, _, dispatch, rfl, _, _, _, _, _, _⟩ := affine
    obtain ⟨_, _, crossed, rfl, _, _, _, _⟩ := dispatch
    obtain ⟨_, rfl, _, _⟩ := crossed
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ entryEvent)))))


end Discv5.ENRDecode.ARM64
