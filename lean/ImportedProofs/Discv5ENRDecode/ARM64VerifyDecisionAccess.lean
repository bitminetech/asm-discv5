import ImportedProofs.Discv5ENRDecode.ARM64VerifyPointAccess
import ImportedProofs.Discv5ENRDecode.ARM64AffineCompleteAccess
import ImportedProofs.Secp256k1Verify.ARM64.Serial

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.AES128CTR.ARM64 (instruction_register_frame preservesRegisters)
open Discv5.Imported.Secp256k1Verify.ARM64

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem verifyNormalizeReady {base : BitVec 64} {s : State} {events : List InstructionObservation}
    (shape : NormalizeTrace s events) (pc : s.pc = base + 0x288#64)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (sum : availableSpan paint known (s.sp + 384#64) 96)
    (table : availableSpan paint known (base + 0x1248#64) 72)
    (exponent : availableSpan paint known (base + 0x1398#64) 32) :
    ReplayReady paint known (events.map observationAccesses) ∧
    availableSpan paint (replayWritten known (events.map observationAccesses)) (s.sp + 480#64) 32 := by
  obtain ⟨call, phases, rfl⟩ := shape
  let site := Site.normalize
  let prelude := decodedEvents site.arguments s ++ [instructionObservation site.branch (runDecoded site.arguments s)]
  let afterPrelude := replayWritten known (prelude.map observationAccesses)
  have regs := site.operands base s pc
  have source : availableSpan paint afterPrelude ((site.enter s).readReg64 .x1) 96 := by
    rw [regs.first]
    exact availableSpan_after sum _
  have field : availableSpan paint afterPrelude ((site.enter s).pc +
      BitVec.ofNat 64 Discv5.Imported.Secp256k1PointAffine.ARM64.modulusOffset) 72 := by
    rw [regs.pc]
    change availableSpan paint afterPrelude (base + 0xc80#64 + 0x5c8#64) 72
    rw [BitVec.add_assoc]
    exact availableSpan_after table _
  have power : availableSpan paint afterPrelude ((site.enter s).pc +
      BitVec.ofNat 64 Discv5.Imported.Secp256k1PointAffine.ARM64.exponentOffset) 32 := by
    rw [regs.pc]
    change availableSpan paint afterPrelude (base + 0xc80#64 + 0x718#64) 32
    rw [BitVec.add_assoc]
    exact availableSpan_after exponent _
  obtain ⟨pre, wrote⟩ := affineTraceReady phases.first phases.exitGrants paint afterPrelude source field power
  let child := Discv5.Imported.Secp256k1PointAffine.ARM64.trace call.view.prefix phases.first.out
  change ReplayReady paint known ((prelude ++ child).map observationAccesses) ∧
    availableSpan paint (replayWritten known ((prelude ++ child).map observationAccesses)) _ _
  rw [List.map_append, replayReady_append, replayWritten_append]
  refine ⟨⟨verifyPointPreludeReady site s paint known (by decide) (by decide), pre⟩, ?_⟩
  intro i small _
  change replayWritten afterPrelude (child.map observationAccesses) (s.sp + 480#64 + BitVec.ofNat 64 i)
  change replayWritten afterPrelude (child.map observationAccesses) (s.sp + BitVec.ofNat 64 site.destination + BitVec.ofNat 64 i)
  rw [← regs.destination]
  exact wrote i (by omega)

private theorem verifyLoadLocalReady (s : State) (off : Nat) (fit : off < 4096)
    (a b c d : Reg)
    (kept : preservesRegisters (· == 15) (Instr.ldp .W64 false a b (.Offset .x15 0)) = true)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (value : availableSpan paint known (s.sp + BitVec.ofNat 64 off) 32) :
    ReplayReady paint known ((decodedEvents ([address .x15 .sp off] ++
      [.ldp .W64 false a b (.Offset .x15 0), .ldp .W64 false c d (.Offset .x15 16)]) s).map observationAccesses) := by
  rw [decodedEvents_append, List.map_append, replayReady_append]
  refine ⟨keccakReadyNoReads (wrapperNoRead_events rfl _), ?_⟩
  let middle := runDecoded [address .x15 .sp off] s
  have immediate : (BitVec.ofNat 12 off).setWidth 64 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt fit]
  have ptr : middle.readReg64 .x15 = s.sp + BitVec.ofNat 64 off := by
    simp [middle, runDecoded, address, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x15,
      State.advancePC, addWithCarry64_add, immediate]
  apply paddedReads ((instruction_register_frame (· == 15) middle _ kept).regs 15#5 rfl)
  rw [ptr]
  exact availableSpan_after value _

theorem verifyDecisionReady {s out : State} {events : List InstructionObservation}
    (shape : DecisionTrace s out events) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (affine : availableSpan paint known (s.sp + 480#64) 32)
    (signature : availableSpan paint known (s.sp + 544#64) 32)
    (order : availableSpan paint known (s.readReg64 .x26) 32) :
    ReplayReady paint known (events.map observationAccesses) := by
  obtain ⟨a, b, _, _, _, rfl, orderAt, _, sp, _, _⟩ := shape
  simp only [List.map_append, replayReady_append]
  refine ⟨⟨verifyLoadLocalReady s 480 (by decide) .x9 .x10 .x11 .x12 (by decide) paint known affine,
    verifyReduceReady (by rw [orderAt]; exact availableSpan_after order _)⟩, ?_⟩
  let front := [address .x15 .sp 544] ++
    [Instr.ldp .W64 false .x13 .x14 (.Offset .x15 0), Instr.ldp .W64 false .x15 .x16 (.Offset .x15 16)]
  have same : comparePoint = front ++ comparePoint.drop 3 := rfl
  rw [same, decodedEvents_append, List.map_append, replayReady_append]
  refine ⟨verifyLoadLocalReady b 544 (by decide) .x13 .x14 .x15 .x16 (by decide) paint _ ?_,
    keccakReadyNoReads (wrapperNoRead_events (by decide) _)⟩
  rw [sp, replayWritten_append]
  exact availableSpan_after (availableSpan_after signature _) _

end Discv5.ENRDecode.ARM64
