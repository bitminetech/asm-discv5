import ImportedProofs.Discv5ENRDecode.ARM64LiftStagesAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode save_code_events)
open Crypto.AES128CTR.ARM64 (instruction_register_frame)
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.Imported.Secp256k1LiftX.ARM64
open Crypto.P256.PointLoad.ARM64
  (coordinateAddress loadCoordinate readModulus compareModulus read_coordinate CoordinateGrants)

theorem pairedReadSpan (s : State) (base lo hi left right : Reg) (r : BitVec 5)
    (baseGpr : base = .gpr r)
    (keeps : Crypto.AES128CTR.ARM64.preservesRegisters (fun i => i == r.toNat)
      (.ldp .W64 false lo hi (.Offset base 0)) = true) :
    List.flatMap (fun e => (observationAccesses e).reads)
      (decodedEvents [.ldp .W64 false lo hi (.Offset base 0), .ldp .W64 false left right (.Offset base 16)] s) = (keccakFrameSpan 0 32).map (s.readReg64 base + ·) := by
  let op : Instr := .ldp .W64 false lo hi (.Offset base 0)
  let next := execInstWithSvc noSyscalls op s
  have projected : next.readReg64 base = s.readReg64 base := by
    rw [baseGpr]
    exact (instruction_register_frame _ s op keeps).regs r (by simp)
  change (observationAccesses (instructionObservation (.ldp .W64 false lo hi (.Offset base 0)) s)).reads ++
    ((observationAccesses (instructionObservation (.ldp .W64 false left right (.Offset base 16)) next)).reads ++ []) = _
  simp [observationAccesses, instructionObservation, dataAccesses, evalAddrMode,
    accessBytes, keccakFrameSpan, projected, List.map_map, BitVec.add_assoc]
  rfl

theorem readyFromSpan {events : List InstructionObservation} (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) (start : BitVec 64) (width : Nat)
    (reads : events.flatMap (fun e => (observationAccesses e).reads) = (keccakFrameSpan 0 width).map (start + ·))
    (available : availableSpan paint known start width) : ReplayReady paint known (events.map observationAccesses) := by
  apply keccakReadyWithReads
  intro e member p read marked
  have observed : p ∈ events.flatMap (fun e => (observationAccesses e).reads) :=
    List.mem_flatMap.mpr ⟨e, member, read⟩
  rw [reads] at observed
  obtain ⟨offset, taken, rfl⟩ := List.mem_map.mp observed
  obtain ⟨i, fits, rfl⟩ := List.mem_map.mp taken
  change paint (start + (0#64 + BitVec.ofNat 64 i)) = true at marked
  change known (start + (0#64 + BitVec.ofNat 64 i))
  rw [BitVec.zero_add] at marked ⊢
  exact available i (List.mem_range.mp fits) marked

theorem liftTagAccess {s : State} (entry : PrefixEntry s) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) (tag : paint (s.readReg64 .x1) = true → known (s.readReg64 .x1)) :
    ReplayReady paint known ((decodedEvents Block.tag.ops s).map observationAccesses) := by
  let saved := saveCode 96#64 ++ setup
  let opened := runDecoded saved s
  have access := entry.stackWrites
  have noReads : ReplayReady paint known ((decodedEvents saved s).map observationAccesses) := by
    apply keccakReadyNoReads
    intro e member
    change e ∈ decodedEvents (saveCode 96#64 ++ setup) s at member
    rw [decodedEvents_append, save_code_events _ _ access.aligned access.frameAligned access.saved,
      List.mem_append] at member
    rcases member with first | later
    · exact armFrameEnterNoReads _ _ _ _ first
    · exact wrapperNoRead_events (ops := setup) (by decide +kernel) _ _ later
  rw [tag_code, decodedEvents_append, List.map_append, replayReady_append]
  refine ⟨noReads, ?_⟩
  apply keccakReadyWithReads
  intro e member p read marked
  have shape : decodedEvents testTag opened =
      instructionObservation (testTag[0]) opened ::
        decodedEvents (testTag.drop 1) (execInstWithSvc noSyscalls testTag[0] opened) := rfl
  change e ∈ decodedEvents testTag opened at member
  rw [shape, List.mem_cons] at member
  rcases member with rfl | later
  · have address : opened.readReg64 .x20 = s.readReg64 .x1 := (open_frame s entry.stackWrites).input
    change p ∈ [opened.readReg64 .x20 + 0#64 + BitVec.ofNat 64 0] at read
    obtain rfl := List.mem_singleton.mp read
    rw [address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at marked ⊢
    exact replayWritten_iff.mpr (.inl (tag marked))
  · rw [wrapperNoRead_events (ops := testTag.drop 1) (by decide +kernel) _ _ later] at read
    contradiction

attribute [local irreducible] afterTag

private theorem liftCoordinateReads (s : State) (grant : CoordinateGrants (coordinatePointer s))
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (coordinate : availableSpan paint known (s.readReg64 .x20 + 1#64) 32)
    (table : availableSpan paint known (s.readReg64 .x28) 32) :
    ReplayReady paint known ((decodedEvents Block.coordinate.ops s).map observationAccesses) := by
  let p := coordinatePointer s
  let q := coordinateRead s
  let head := [coordinateAddress 1]
  let pair : List Instr := loadCoordinate.take 2
  let rev := loadCoordinate.drop 2
  have xReg : p.readReg64 .x15 = s.readReg64 .x20 + 1#64 := by
    rw [(coordinate_pointer s).1]
  have tableReg : q.readReg64 .x28 = s.readReg64 .x28 := by
    change (runDecoded loadCoordinate p).readReg64 .x28 = _
    rw [(read_coordinate p grant).pool]
    change (coordinatePointer s).readReg64 .x28 = _
    exact (coordinate_pointer_frame s).2.2.2.2.2
  have xReads : (decodedEvents loadCoordinate p).flatMap (fun e => (observationAccesses e).reads) =
      (keccakFrameSpan 0 32).map ((s.readReg64 .x20 + 1#64) + ·) := by
    have shape : loadCoordinate = pair ++ rev := rfl
    have load := pairedReadSpan p .x15 .x12 .x11 .x10 .x9 15#5 rfl (by decide +kernel)
    have zero : (decodedEvents rev (runDecoded pair p)).flatMap (fun e => (observationAccesses e).reads) = [] := rfl
    rw [shape, decodedEvents_append, List.flatMap_append, zero, List.append_nil]
    rw [xReg] at load
    exact load
  have tableReads : (decodedEvents readModulus q).flatMap (fun e => (observationAccesses e).reads) =
      (keccakFrameSpan 0 32).map ((s.readReg64 .x28) + ·) := by
    have read := pairedReadSpan q .x28 .x13 .x14 .x15 .x16 28#5 rfl (by decide +kernel)
    change (decodedEvents [.ldp .W64 false .x13 .x14 (.Offset .x28 0),
      .ldp .W64 false .x15 .x16 (.Offset .x28 16)] q).flatMap _ = _
    rw [read, tableReg]
  let tail := compareModulus ++ [.bCond .CS 0x148]
  have prelim : Block.coordinate.ops = ((head ++ loadCoordinate) ++ readModulus) ++ tail := by
    rw [coordinate_code]
    rfl
  have trace : decodedEvents Block.coordinate.ops s =
      ((decodedEvents head s ++ decodedEvents loadCoordinate p) ++
        decodedEvents readModulus q) ++ decodedEvents tail (modulusRead s) := by
    rw [prelim, decodedEvents_append, decodedEvents_append, decodedEvents_append,
      run_append, run_append]
    rfl
  rw [trace, List.map_append, replayReady_append]
  constructor
  · rw [List.map_append, replayReady_append]
    constructor
    · rw [List.map_append, replayReady_append]
      refine ⟨keccakReadyNoReads (wrapperNoRead_events (ops := head) (by decide +kernel) _), ?_⟩
      exact readyFromSpan _ _ _ _ xReads (availableSpan_after coordinate _)
    · exact readyFromSpan _ _ _ _ tableReads (availableSpan_after table _)
  · apply keccakReadyNoReads
    intro e event
    obtain ⟨i, fits, loc⟩ := List.mem_iff_getElem.mp event
    have small : i < 5 := fits
    rw [← loc]
    interval_cases i <;> rfl

theorem liftCoordinateAccess {s : State} (entry : PrefixEntry s)
    (grant : CoordinateGrants (coordinatePointer (afterTag s))) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) (coordinate : availableSpan paint known (s.readReg64 .x1 + 1#64) 32)
    (table : availableSpan paint known (s.pc + BitVec.ofNat 64 modulusOffset) 32) :
    ReplayReady paint known ((decodedEvents Block.coordinate.ops (afterTag s)).map observationAccesses) := by
  have outcome := tag_outcome s entry
  exact liftCoordinateReads (afterTag s) grant paint known
    ((congrArg (· + 1#64) outcome.input).symm ▸ coordinate) (outcome.modulus.symm ▸ table)

private theorem localStoreWrites (store : LocalStore) (s : State) :
    (decodedEvents store.setup s).flatMap (fun e => (observationAccesses e).writes) =
      (keccakFrameSpan 0 32).map ((s.sp + store.slot) + ·) := by
  let keep : Nat → Bool := fun i => i == 13 || i == 15
  have hold (first : Instr) (u : State) (checked : Crypto.AES128CTR.ARM64.preservesRegisters keep first = true) :
      (execInstWithSvc noSyscalls first u).readReg64 .x13 = u.readReg64 .x13 ∧
        (execInstWithSvc noSyscalls first u).readReg64 .x15 = u.readReg64 .x15 := by
    have frame := instruction_register_frame keep u first checked
    exact ⟨frame.regs 13#5 (by decide), frame.regs 15#5 (by decide)⟩
  cases store with
  | coordinate =>
    let head := execInstWithSvc noSyscalls (LocalStore.coordinate.setup[0]) s
    let next := execInstWithSvc noSyscalls (LocalStore.coordinate.setup[1]) head
    have addr : head.readReg64 .x15 = s.sp + 0#64 := by
      change (s.writeReg64 .x15 (AddWithCarry64 s.sp 0 false).1).advancePC.readReg64 .x15 = _
      rw [addWithCarry64_add]
      rfl
    have stable : next.readReg64 .x15 = head.readReg64 .x15 :=
      (hold _ head (by decide +kernel)).2
    change (observationAccesses (instructionObservation LocalStore.coordinate.setup[1] head)).writes ++
      ((observationAccesses (instructionObservation LocalStore.coordinate.setup[2] next)).writes ++ []) = _
    simp [LocalStore.setup, LocalStore.slot, observationAccesses, instructionObservation, dataAccesses,
      evalAddrMode, accessBytes, keccakFrameSpan, stable, addr, BitVec.add_assoc, List.map_map]
    rfl
  | one =>
    let head := execInstWithSvc noSyscalls (LocalStore.one.setup[0]) s
    let middle := execInstWithSvc noSyscalls (LocalStore.one.setup[1]) head
    let next := execInstWithSvc noSyscalls (LocalStore.one.setup[2]) middle
    have addr : head.readReg64 .x13 = s.sp + 128#64 := by
      change (s.writeReg64 .x13 (AddWithCarry64 s.sp 128 false).1).advancePC.readReg64 .x13 = _
      rw [addWithCarry64_add]
      rfl
    have stable : middle.readReg64 .x13 = s.sp + 128#64 :=
      (hold _ head (by decide +kernel)).1.trans addr
    have stable' : next.readReg64 .x13 = s.sp + 128#64 :=
      (hold _ middle (by decide +kernel)).1.trans stable
    change (observationAccesses (instructionObservation LocalStore.one.setup[2] middle)).writes ++
      ((observationAccesses (instructionObservation LocalStore.one.setup[3] next)).writes ++ []) = _
    simp [LocalStore.setup, LocalStore.slot, observationAccesses, instructionObservation, dataAccesses,
      evalAddrMode, accessBytes, keccakFrameSpan, stable, stable', BitVec.add_assoc, List.map_map]
    rfl
  | zero =>
    let head := execInstWithSvc noSyscalls (LocalStore.zero.setup[0]) s
    let next := execInstWithSvc noSyscalls (LocalStore.zero.setup[1]) head
    have addr : head.readReg64 .x13 = s.sp + 160#64 := by
      change (s.writeReg64 .x13 (AddWithCarry64 s.sp 160 false).1).advancePC.readReg64 .x13 = _
      rw [addWithCarry64_add]
      rfl
    have stable : next.readReg64 .x13 = head.readReg64 .x13 :=
      (hold _ head (by decide +kernel)).1
    change (observationAccesses (instructionObservation LocalStore.zero.setup[1] head)).writes ++
      ((observationAccesses (instructionObservation LocalStore.zero.setup[2] next)).writes ++ []) = _
    simp [LocalStore.setup, LocalStore.slot, observationAccesses, instructionObservation, dataAccesses,
      evalAddrMode, accessBytes, keccakFrameSpan, stable, addr, BitVec.add_assoc, List.map_map]
    rfl

theorem liftLocalStoreAccess (store : LocalStore) (s : State) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) :
    ReplayReady paint known ((decodedEvents store.setup s).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((decodedEvents store.setup s).map observationAccesses)
      (s.sp + store.slot + BitVec.ofNat 64 i) := by
  refine ⟨keccakReadyNoReads (wrapperNoRead_events (ops := store.setup)
    (by cases store <;> decide +kernel) _), ?_⟩
  intro i small
  apply replayWritten_iff.mpr
  have seen : s.sp + store.slot + BitVec.ofNat 64 i ∈
      (decodedEvents store.setup s).flatMap (fun e => (observationAccesses e).writes) := by
    rw [localStoreWrites]
    exact List.mem_map.mpr ⟨0#64 + BitVec.ofNat 64 i,
      List.mem_map_of_mem (List.mem_range.mpr small), by rw [BitVec.zero_add]⟩
  obtain ⟨e, member, wrote⟩ := List.mem_flatMap.mp seen
  exact .inr ⟨_, List.mem_map_of_mem member, wrote⟩

end Discv5.ENRDecode.ARM64
