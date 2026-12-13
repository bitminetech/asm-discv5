import ImportedProofs.Secp256k1PublicKey.ARM64.Children
import ImportedProofs.Secp256k1PublicKey.ARM64.SuccessTrace
import ImportedProofs.Secp256k1PointMul.ARM64.Equal
import ImportedProofs.Secp256k1PointAffine.ARM64.Baseline

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Secp256k1PointMul.ARM64 (SamePublic destination scalar source instructionCount view_reg view_sp)
open Secp256k1PointAffine.ARM64 (WrapperPublic trace_length)

set_option linter.unusedSimpArgs false in
private theorem mulPointers (s : State) :
    (execute mulBranch s).readReg64 .x0 = s.readReg64 .x0 ∧
    (execute mulBranch s).readReg64 .x1 = s.readReg64 .x1 ∧
    (execute mulBranch s).readReg64 .x2 = s.readReg64 .x2 := by
  simp [mulBranch, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option linter.unusedSimpArgs false in
private theorem affinePointers (s : State) :
    (execute affineBranch s).readReg64 .x0 = s.readReg64 .x0 ∧
    (execute affineBranch s).readReg64 .x1 = s.readReg64 .x1 := by
  simp [affineBranch, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 10000000 in
theorem ChildTrace.public {base : BitVec 64} {s t : State} {left right : List InstructionObservation}
    {outS outT : State}
    (a : ChildTrace base s left outS) (b : ChildTrace base t right outT)
    (pc : s.pc = base + BitVec.ofNat 64 mulCall) (same : PublicRegisters [0, 1, 2, 20] s t) :
    left = right := by
  have cS := mul_branch base s pc
  have cT := mul_branch base t (same.pc.symm.trans pc)
  have child : SamePublic a.invocation b.invocation := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [a.entry, b.entry, mulEntryView, mulEntryView, view_sp, view_sp, cS.2.2.2, cT.2.2.2]
      exact same.stack
    · change a.invocation.cpu.readReg64 .x0 = b.invocation.cpu.readReg64 .x0
      rw [a.entry, b.entry, mulEntryView, mulEntryView, view_reg, view_reg, (mulPointers s).1, (mulPointers t).1]
      exact same.values 0 (by decide)
    · change a.invocation.cpu.readReg64 .x1 = b.invocation.cpu.readReg64 .x1
      rw [a.entry, b.entry, mulEntryView, mulEntryView, view_reg, view_reg, (mulPointers s).2.1, (mulPointers t).2.1]
      exact same.values 1 (by decide)
    · change a.invocation.cpu.readReg64 .x2 = b.invocation.cpu.readReg64 .x2
      rw [a.entry, b.entry, mulEntryView, mulEntryView, view_reg, view_reg, (mulPointers s).2.2, (mulPointers t).2.2]
      exact same.values 2 (by decide)
    · rw [a.entry, b.entry, mulEntryView, mulEntryView, view_reg, view_reg, cS.2.1, cT.2.1]
  have mulEvents := a.product.public_trace child b.product
  have args : PublicRegisters [20] a.mulOut b.mulOut := by
    refine ⟨a.mulPC.trans b.mulPC.symm, a.mulSP.trans (same.stack.trans b.mulSP.symm), ?_⟩
    intro r member
    rw [List.mem_singleton.mp member]
    exact a.mulOutput.trans ((same.values 20 (by decide)).trans b.mulOutput.symm)
  have liveS : (affineSite a.mulOut).status = .Running :=
    (affine_arguments a.mulOut).live.trans a.mulLive
  have liveT : (affineSite b.mulOut).status = .Running :=
    (affine_arguments b.mulOut).live.trans b.mulLive
  obtain ⟨argsEvents, next⟩ := affine_args_trace_public args a.mulPC
    a.argsLoaded b.argsLoaded liveS liveT
  have site : (affineSite a.mulOut).pc = base + BitVec.ofNat 64 affineCall := by
    rw [show (affineSite a.mulOut).pc = _ from (affine_arguments a.mulOut).pc, a.mulPC]
    simp [affineCall, BitVec.add_assoc]
  have aS := affine_branch base (affineSite a.mulOut) site
  have aT := affine_branch base (affineSite b.mulOut) (next.pc.symm.trans site)
  have affine : WrapperPublic (enterAffine a.mulOut) (enterAffine b.mulOut) := by
    unfold enterAffine
    refine ⟨aS.1.trans aT.1.symm, ?_, ?_, ?_, aS.2.1.trans aT.2.1.symm⟩
    · rw [aS.2.2.2, aT.2.2.2]
      exact next.stack
    · rw [(affinePointers _).1, (affinePointers _).1]
      exact next.values 0 (by decide)
    · rw [(affinePointers _).2, (affinePointers _).2]
      exact next.values 1 (by decide)
  have affineView : WrapperPublic (affineEntryView (enterAffine a.mulOut))
      (affineEntryView (enterAffine b.mulOut)) := by
    exact ⟨affine.pc, affine.sp, by simpa only [affineEntryView, view_reg] using affine.out,
      by simpa only [affineEntryView, view_reg] using affine.input,
      by simpa only [affineEntryView, view_reg] using affine.link⟩
  have affineEvents := affineView.full_trace a.entryAffine b.entryAffine a.affineStages b.affineStages
  have callMul : instructionObservation mulBranch s = instructionObservation mulBranch t :=
    call_observation_public _ same.pc same.stack
  have callAffine : instructionObservation affineBranch (affineSite a.mulOut) =
      instructionObservation affineBranch (affineSite b.mulOut) :=
    call_observation_public _ next.pc next.stack
  rw [a.shape, b.shape, callMul, mulEvents, argsEvents, callAffine, affineEvents]

theorem ChildTrace.bound {base : BitVec 64} {s : State} {events : List InstructionObservation}
    {out : State} (run : ChildTrace base s events out) : events.length ≤ instructionCount + 116674 := by
  have affine := trace_length run.entryAffine.prefix run.affineStages.first.out
  rw [run.shape]
  simp only [List.length_append, List.length_cons, List.length_nil, run.product.steps, decodedEvents_length]
  have args : prepareAffine.length = 2 := by decide +kernel
  omega

end Discv5.Imported.Secp256k1PublicKey.ARM64
