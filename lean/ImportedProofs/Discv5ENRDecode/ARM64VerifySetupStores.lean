import ImportedProofs.Discv5ENRDecode.ARM64VerifyHashAccess
import ImportedProofs.Secp256k1Verify.ARM64.PrepareCode

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.AES128CTR.ARM64 (instruction_register_frame)
open Discv5.Imported.Secp256k1Verify.ARM64
open Crypto.X25519.Mul.ARM64 (movz)

set_option maxRecDepth 14000
set_option linter.unusedSimpArgs false

private theorem twoStoresWrite (s : State) (ptr : Reg) (data0 data1 data2 data3 : Reg)
    (same : (execute (.stp .W64 data0 data1 (.Offset ptr 0)) s).readReg64 ptr = s.readReg64 ptr) :
    (decodedEvents [.stp .W64 data0 data1 (.Offset ptr 0), .stp .W64 data2 data3 (.Offset ptr 16)] s).flatMap
      (fun e => (observationAccesses e).writes) = (keccakFrameSpan 0 32).map (s.readReg64 ptr + ·) := by
  change (observationAccesses (instructionObservation (.stp .W64 data0 data1 (.Offset ptr 0)) s)).writes ++
    ((observationAccesses (instructionObservation (.stp .W64 data2 data3 (.Offset ptr 16))
      (execute (.stp .W64 data0 data1 (.Offset ptr 0)) s))).writes ++ []) = _
  have kept : (execute (.stp .W64 data0 data1 (.Offset ptr 0#64)) s).readReg64 ptr = s.readReg64 ptr := same
  simp [observationAccesses, instructionObservation, dataAccesses, evalAddrMode, accessBytes, keccakFrameSpan,
    kept, List.map_map, BitVec.add_assoc]
  rfl

private theorem spanWrite {events : List InstructionObservation} {p : BitVec 64}
    (covers : (events.flatMap fun e => (observationAccesses e).writes) = (keccakFrameSpan 0 32).map (p + ·))
    (known : BitVec 64 → Prop) :
    ∀ i < 32, replayWritten known (events.map observationAccesses) (p + BitVec.ofNat 64 i) := by
  intro i small
  have found := List.mem_map_of_mem (f := (p + ·)) (List.mem_map_of_mem (f := fun j => 0#64 + BitVec.ofNat 64 j)
    (List.mem_range.mpr small))
  change p + (0#64 + BitVec.ofNat 64 i) ∈ (keccakFrameSpan 0 32).map (p + ·) at found
  rw [BitVec.zero_add, ← covers] at found
  obtain ⟨event, inTrace, write⟩ := List.mem_flatMap.mp found
  exact replayWritten_iff.mpr (.inr ⟨observationAccesses event, List.mem_map_of_mem inTrace, write⟩)

theorem verifyStoreScalarWritten (s : State) (off : Nat)
    (fits : off < 4096) (known : BitVec 64 → Prop) :
    ∀ i < 32, replayWritten known ((decodedEvents (storeScalar off) s).map observationAccesses)
      (s.sp + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  let mid := runDecoded [address .x15 .sp off] s
  let stores : List Instr := [.stp .W64 .x9 .x10 (.Offset .x15 0), .stp .W64 .x11 .x12 (.Offset .x15 16)]
  have immediate : (BitVec.ofNat 12 off).setWidth 64 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt fits]
  have ptr : mid.readReg64 .x15 = s.sp + BitVec.ofNat 64 off := by
    simp [mid, runDecoded, address, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x15,
      State.advancePC, addWithCarry64_add, immediate]
  have same : (execute stores[0] mid).readReg64 .x15 = mid.readReg64 .x15 :=
    (instruction_register_frame (· == 15) mid stores[0] (by decide +kernel)).regs 15#5 (by decide)
  have writes : ((decodedEvents stores mid).flatMap fun e => (observationAccesses e).writes) =
      (keccakFrameSpan 0 32).map ((s.sp + BitVec.ofNat 64 off) + ·) := by
    rw [← ptr]
    exact twoStoresWrite _ _ _ _ _ _ same
  intro i hi
  apply knownFromEarlier (first := decodedEvents stores mid)
  · intro event member
    change event ∈ decodedEvents ([address .x15 .sp off] ++ stores) s
    rw [decodedEvents_append]
    exact List.mem_append_right _ member
  · exact spanWrite writes known i hi

theorem verifyStoreOneWritten (s : State) (known : BitVec 64 → Prop) :
    ∀ i < 32, replayWritten known ((decodedEvents storeOne s).map observationAccesses)
      (s.sp + 768#64 + BitVec.ofNat 64 i) := by
  let prep := [address .x13 .sp 768, movz .x9 1]
  let mid := runDecoded prep s
  let stores : List Instr := [.stp .W64 .x9 .xzr (.Offset .x13 0), .stp .W64 .xzr .xzr (.Offset .x13 16)]
  have ptr : mid.readReg64 .x13 = s.sp + 768#64 := by
    simp [mid, prep, runDecoded, address, movz, execInstWithSvc, execAddSubImm, execMoveWide, evalAddSub,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      Reg.x9, Reg.x13, State.advancePC, addWithCarry64_add]
  have same : (execute stores[0] mid).readReg64 .x13 = mid.readReg64 .x13 :=
    (instruction_register_frame (· == 13) mid stores[0] (by decide +kernel)).regs 13#5 (by decide)
  have writes : ((decodedEvents stores mid).flatMap fun e => (observationAccesses e).writes) =
      (keccakFrameSpan 0 32).map ((s.sp + 768#64) + ·) := by
    rw [← ptr]
    exact twoStoresWrite _ _ _ _ _ _ same
  intro i hi
  apply knownFromEarlier (first := decodedEvents stores mid)
  · intro event member
    change event ∈ decodedEvents (prep ++ stores) s
    rw [decodedEvents_append]
    exact List.mem_append_right _ member
  · exact spanWrite writes known i hi

theorem verifyReadSWritten {s t : State} {events : List InstructionObservation}
    (shape : hasReadSTrace s t events) (known : BitVec 64 → Prop) :
    ∀ i < 32, replayWritten known (events.map observationAccesses) (s.sp - 928#64 + 544#64 + BitVec.ofNat 64 i) := by
  obtain ⟨before, front, _, _, sp, _, _, rfl, _⟩ := shape
  intro i small
  rw [← sp]
  apply knownFromEarlier (first := decodedEvents (storeScalar 544) before)
  · intro event member
    apply List.mem_append_right
    rw [loadS, decodedEvents_append, decodedEvents_append, decodedEvents_append]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))
  · exact verifyStoreScalarWritten before 544 (by decide) known i small

theorem verifyAcceptedSignatureWritten {s t : State} {events : List InstructionObservation}
    (shape : hasAcceptedSignatureTrace s t events) (known : BitVec 64 → Prop) :
    (∀ i < 32, replayWritten known (events.map observationAccesses) (s.sp - 928#64 + 544#64 + BitVec.ofNat 64 i)) ∧
    (∀ i < 32, replayWritten known (events.map observationAccesses) (s.sp - 928#64 + 576#64 + BitVec.ofNat 64 i)) := by
  obtain ⟨before, front, range, _, sp, _, rfl, _⟩ := shape
  constructor
  · obtain ⟨_, _, compared, _, _, _, rfl, _⟩ := range
    obtain ⟨_, _, zero, _, _, _, rfl, _⟩ := compared
    obtain ⟨_, _, read, _, _, _, rfl, _⟩ := zero
    intro i small
    exact knownFromEarlier (fun event member => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ member)))) (verifyReadSWritten read known i small)
  · intro i small
    rw [← sp]
    exact knownFromEarlier (fun event member => List.mem_append_right _ member)
      (verifyStoreScalarWritten before 576 (by decide) known i small)

theorem verifyPrepareHashWritten {s t : State} {events : List InstructionObservation}
    (shape : PrepareHashTrace s t events) (known : BitVec 64 → Prop) :
    ∀ i < 32, replayWritten known (events.map observationAccesses) (s.sp + 608#64 + BitVec.ofNat 64 i) := by
  obtain ⟨loaded, reduced, _, _, _, rfl, _, sp, _, _⟩ := shape
  intro i small
  rw [← sp]
  exact knownFromEarlier (fun event member => List.mem_append_right _ (List.mem_append_right _ member))
    (verifyStoreScalarWritten reduced 608 (by decide) known i small)

theorem verifyAcceptedSignaturePointWritten {s t : State} {events : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (operands : VerifySignatureOperands s paint known)
    (shape : hasAcceptedSignatureTrace s t events) :
    ∀ i < 96, replayWritten known (events.map observationAccesses) (s.sp - 928#64 + BitVec.ofNat 64 i) := by
  obtain ⟨_, _, rangeS, _, _, _, rfl, _⟩ := shape
  obtain ⟨_, _, compareS, _, _, _, rfl, _⟩ := rangeS
  obtain ⟨_, _, zeroS, _, _, _, rfl, _⟩ := compareS
  obtain ⟨_, _, readS, _, _, _, rfl, _⟩ := zeroS
  obtain ⟨_, _, rangeR, _, _, _, _, rfl, _⟩ := readS
  obtain ⟨_, _, compareR, _, _, _, rfl, _⟩ := rangeR
  obtain ⟨_, _, zeroR, _, _, _, _, rfl, _⟩ := compareR
  obtain ⟨_, _, readR, _, _, _, rfl, _⟩ := zeroR
  obtain ⟨_, _, dispatch, _, _, _, success, _, rfl, _⟩ := readR
  intro i small
  have wrote := (verifyDispatchEvidence entry dispatch paint known operands.key operands.image).2 success i small
  exact knownFromEarlier (fun e hm =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm))))))))) wrote

end Discv5.ENRDecode.ARM64
