import ImportedProofs.Discv5ENRDecode.ARM64VerifySignatureAccess
import ImportedProofs.Secp256k1Verify.ARM64.PrepareHash

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1Verify.ARM64
open Discv5.Imported.Secp256k1LiftX (ProjectivePoint)

set_option maxRecDepth 14000
set_option linter.unusedSimpArgs false

theorem verifyReduceReady {s : State} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (ready : availableSpan paint known (s.readReg64 .x26) 32) :
    ReplayReady paint known ((decodedEvents reduceOrder s).map observationAccesses) := by
  rw [reduceOrder, decodedEvents_append, List.map_append, replayReady_append]
  exact ⟨verifyLoadBoundReady (.inl rfl) ready,
    keccakReadyNoReads (wrapperNoRead_events (by decide +kernel) _)⟩

private theorem hashOrderPtr (s : State) :
    (runDecoded (loadBE .x20) s).readReg64 .x26 = s.readReg64 .x26 := by
  simp (config := { decide := true }) [loadBE, runDecoded, execInstWithSvc, execLdp,
    execDataProc1, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    State.setStatus, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
    State.advancePC, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12,
    Reg.x20, Reg.x26]
  split <;> simp [State.setStatus] <;> split <;> rfl

theorem verifyPrepareHashAccess {s t u : State} {point : ProjectivePoint}
    {head tail : List InstructionObservation} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (ops : VerifySignatureOperands s paint known)
    (digest : availableSpan paint known (s.readReg64 .x1) 32)
    (admitted : AdmittedScalars s t point) (access : VerifySignatureAccess s head paint known)
    (shape : PrepareHashTrace t u tail) :
    VerifySignatureAccess s (head ++ tail) paint known := by
  obtain ⟨loaded, reduced, rfl, _, _, rfl, _, _, _, _⟩ := shape
  apply access.append
  rw [List.map_append, List.map_append, replayReady_append, replayReady_append]
  refine ⟨verifyLoadBEReady (.inr (.inl rfl)) ?_, verifyReduceReady ?_,
    keccakReadyNoReads (wrapperNoRead_events (by decide) _)⟩
  · rw [admitted.pointers.hash]
    exact availableSpan_after digest _
  · rw [hashOrderPtr, admitted.pointers.order]
    exact availableSpan_after (availableSpan_after (availableSpan_slice ops.image orderRecordOffset 32
      (by decide +kernel)) _) _

end Discv5.ENRDecode.ARM64
