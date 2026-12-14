import ImportedProofs.Discv5ENRDecode.ARM64VerifyLiftAccess
import ImportedProofs.Secp256k1Verify.ARM64.SignatureReturn

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.P256.PointLoad.ARM64 (compareModulus)
open Discv5.Imported.Secp256k1Verify.ARM64

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

private theorem loadPairReads {s : State} {src lo hi : Reg} {off : BitVec 64} :
    (observationAccesses (instructionObservation (.ldp .W64 false lo hi (.Offset src off)) s)).reads =
      (List.range 16).map (fun i => s.readReg64 src + off + BitVec.ofNat 64 i) := by
  simp [observationAccesses, instructionObservation, dataAccesses, evalAddrMode, accessBytes,
    List.map_map, BitVec.add_assoc]
  rfl

private theorem pairPreservesBase (s : State) {src lo hi : Reg}
    (caseOk : ((src = .x15 ∨ src = .x20 ∨ src = .x21) ∧ lo = .x12 ∧ hi = .x11) ∨
      ((src = .x26 ∨ src = .x17) ∧ lo = .x13 ∧ hi = .x14)) :
    (execute (.ldp .W64 false lo hi (.Offset src 0)) s).readReg64 src = s.readReg64 src := by
  rcases caseOk with ⟨rfl | rfl | rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl⟩ <;>
    simp (config := { decide := true }) [execute, execInstWithSvc, execLdp, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.advancePC, RegFile.write, RegFile.read,
      Reg.x12, Reg.x11, Reg.x13, Reg.x14, Reg.x15, Reg.x17, Reg.x20, Reg.x21, Reg.x26] <;>
    split <;> rfl

theorem paddedReads {s : State} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    {src first second third fourth : Reg}
    (retains : (execute (.ldp .W64 false first second (.Offset src 0)) s).readReg64 src = s.readReg64 src)
    (ready : availableSpan paint known (s.readReg64 src) 32) :
    ReplayReady paint known ((decodedEvents [.ldp .W64 false first second (.Offset src 0),
      .ldp .W64 false third fourth (.Offset src 16)] s).map observationAccesses) := by
  apply keccakReadyWithReads
  intro event member a read mark
  simp only [decodedEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · rw [loadPairReads] at read
    simp only [accessBytes, List.mem_map, List.mem_range] at read
    obtain ⟨i, small, rfl⟩ := read
    change known (s.readReg64 src + 0#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_zero]
    exact ready i (by omega) (by simpa using mark)
  · change a ∈ (observationAccesses (instructionObservation
      (.ldp .W64 false third fourth (.Offset src 16))
      (execute (.ldp .W64 false first second (.Offset src 0)) s))).reads at read
    rw [loadPairReads, retains] at read
    simp only [accessBytes, List.mem_map, List.mem_range] at read
    obtain ⟨i, small, rfl⟩ := read
    rw [BitVec.add_assoc] at mark ⊢
    change paint (s.readReg64 src + (BitVec.ofNat 64 16 + BitVec.ofNat 64 i)) = true at mark
    change known (s.readReg64 src + (BitVec.ofNat 64 16 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add] at mark ⊢
    exact ready (16 + i) (by omega) mark

theorem verifyLoadBEReady {s : State} {src : Reg}
    (reg : src = .x15 ∨ src = .x20 ∨ src = .x21)
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (ready : availableSpan paint known (s.readReg64 src) 32) :
    ReplayReady paint known ((decodedEvents (loadBE src) s).map observationAccesses) := by
  change ReplayReady paint known ((decodedEvents
    ([.ldp .W64 false .x12 .x11 (.Offset src 0), .ldp .W64 false .x10 .x9 (.Offset src 16)] ++
    [.dataProc1 .W64 .REV .x9 .x9, .dataProc1 .W64 .REV .x10 .x10,
      .dataProc1 .W64 .REV .x11 .x11, .dataProc1 .W64 .REV .x12 .x12]) s).map observationAccesses)
  rw [decodedEvents_append, List.map_append, replayReady_append]
  refine ⟨paddedReads ?_ ready, keccakReadyNoReads (wrapperNoRead_events (by decide) _)⟩
  exact pairPreservesBase s (.inl ⟨reg, rfl, rfl⟩)

theorem verifyLoadBoundReady {s : State} {src : Reg}
    (reg : src = .x26 ∨ src = .x17)
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (ready : availableSpan paint known (s.readReg64 src) 32) :
    ReplayReady paint known ((decodedEvents (loadBound src) s).map observationAccesses) := by
  exact paddedReads (pairPreservesBase s (.inr ⟨reg, rfl, rfl⟩)) ready

theorem verifyReadRReady {s : State} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (ready : availableSpan paint known (s.readReg64 .x21) 32) :
    ReplayReady paint known ((decodedEvents loadR s).map observationAccesses) := by
  change ReplayReady paint known ((decodedEvents ([movz .x23 0] ++ (loadBE .x21 ++ testZero)) s).map observationAccesses)
  rw [decodedEvents_append, List.map_append, replayReady_append]
  refine ⟨keccakReadyNoReads (wrapperNoRead_events (by decide) _), ?_⟩
  rw [decodedEvents_append, List.map_append, replayReady_append]
  refine ⟨verifyLoadBEReady (.inr (.inr rfl)) ?_, keccakReadyNoReads (wrapperNoRead_events (by decide) _)⟩
  have ptr : (runDecoded [movz .x23 0] s).readReg64 .x21 = s.readReg64 .x21 := by rfl
  rw [ptr]
  exact availableSpan_after ready _

theorem verifyCompareRReady {s : State} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (ready : availableSpan paint known (s.readReg64 .x26) 32) :
    ReplayReady paint known ((decodedEvents compareR s).map observationAccesses) := by
  rw [compareR, decodedEvents_append, List.map_append, replayReady_append]
  exact ⟨verifyLoadBoundReady (.inl rfl) ready,
    keccakReadyNoReads (wrapperNoRead_events (by decide +kernel) _)⟩

private theorem loadSPtr (s : State) :
    (runDecoded (storeScalar 544 ++ [address .x15 .x21 32]) s).readReg64 .x15 =
      s.readReg64 .x21 + 32#64 := by
  simp (config := { decide := true }) [storeScalar, address, runDecoded, execInstWithSvc, execStp,
    execAddSubImm, evalAddSub, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, State.setMem, RegFile.write, RegFile.read, Reg.x15, Reg.x21, addWithCarry64_add]
  split <;> simp [State.setStatus] <;> split <;> rfl

theorem verifyReadSReady {s : State} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (ready : availableSpan paint known (s.readReg64 .x21 + 32#64) 32) :
    ReplayReady paint known ((decodedEvents loadS s).map observationAccesses) := by
  change ReplayReady paint known ((decodedEvents ((storeScalar 544 ++ [address .x15 .x21 32]) ++
    loadBE .x15 ++ testZero) s).map observationAccesses)
  rw [decodedEvents_append, List.map_append, replayReady_append]
  refine ⟨?_, keccakReadyNoReads (wrapperNoRead_events (by decide) _)⟩
  rw [decodedEvents_append, List.map_append, replayReady_append]
  refine ⟨keccakReadyNoReads (wrapperNoRead_events (by decide) _), verifyLoadBEReady (.inl rfl) ?_⟩
  rw [loadSPtr]
  exact availableSpan_after ready _

theorem verifyCompareSReady {s : State} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (ready : availableSpan paint known (s.pc + 0x1334#64) 32) :
    ReplayReady paint known ((decodedEvents compareS s).map observationAccesses) := by
  change ReplayReady paint known ((decodedEvents ([.adr false .x17 0x1334] ++ (loadBound .x17 ++ compareLowS)) s).map observationAccesses)
  rw [decodedEvents_append, List.map_append, replayReady_append]
  refine ⟨keccakReadyNoReads (wrapperNoRead_events (by decide) _), ?_⟩
  rw [decodedEvents_append, List.map_append, replayReady_append]
  refine ⟨verifyLoadBoundReady (.inr rfl) ?_, keccakReadyNoReads (wrapperNoRead_events (by decide) _)⟩
  have ptr : (runDecoded [.adr false .x17 0x1334] s).readReg64 .x17 = s.pc + 0x1334#64 := by rfl
  rw [ptr]
  exact availableSpan_after ready _

end Discv5.ENRDecode.ARM64
