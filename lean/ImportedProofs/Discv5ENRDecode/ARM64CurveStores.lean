import ImportedProofs.Discv5ENRDecode.ARM64CurveCall

namespace Discv5.ENRDecode.ARM64.Curve

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Secp256k1.LiftX Crypto.Secp256k1.LiftX.ARM64

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {b : BitVec 64} {s u v : State} {paint : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation} {i : CallIndex}

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (instruction_register_frame)
open Crypto.P256.PointLoad.ARM64 (storeCoordinate)

inductive LocalStore where
  | coordinate | one | zero

def LocalStore.setup : LocalStore → List Instr
  | .coordinate => storeCoordinate 0
  | .one => initCode true
  | .zero => initCode false

def LocalStore.slot : LocalStore → BitVec 64
  | .coordinate => 0
  | .one => 128
  | .zero => 160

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
    simp [LocalStore.setup, LocalStore.slot, storeCoordinate, observationAccesses, instructionObservation, dataAccesses,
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
    simp [LocalStore.setup, LocalStore.slot, initCode, observationAccesses, instructionObservation, dataAccesses,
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
    simp [LocalStore.setup, LocalStore.slot, initCode, observationAccesses, instructionObservation, dataAccesses,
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

end Discv5.ENRDecode.ARM64.Curve
