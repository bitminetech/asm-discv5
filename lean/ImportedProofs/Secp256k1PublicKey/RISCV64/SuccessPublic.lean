import ImportedProofs.Secp256k1PublicKey.RISCV64.SuccessCallable
import ImportedProofs.Secp256k1PointAffine.RISCV64.Bounds

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Access Addr)
open Crypto.Baseline (Region)
open Crypto.X25519.Invert.RISCV64 (execute)
open Secp256k1PointAffine.RISCV64 (Sequence)

structure PublicEntry (s t : CPU) : Prop where
  stack : s.reg 2 = t.reg 2
  key : s.reg 10 = t.reg 10
  output : s.reg 11 = t.reg 11
  returnAddress : s.reg 1 = t.reg 1

private theorem ready_pc {base : Addr} {s : CPU} (h : BodyResources base s) (valid : validScalar (privateValue s)) :
    (dispatched s).pc = base + 0x1ae#64 := valid_dispatch_pc h.entry valid

private theorem arguments_trace (s : CPU) : dataTrace callMultiplyOps s = [[], [], [], []] := rfl

theorem multiply_prefix_public {base : Addr} {s t : CPU} (h : BodyResources base s) (j : BodyResources base t)
    (same : PublicEntry s t) (v : validScalar (privateValue s)) (w : validScalar (privateValue t)) :
    wrapperTrace throughMultiply s = wrapperTrace throughMultiply t := by
  have front : wrapperTrace dispatchOps s = wrapperTrace dispatchOps t := by
    apply linear_trace_agreement (h.entry.pc.trans j.entry.pc.symm) (by decide +kernel)
    rw [dispatch_trace h.entry.pc, dispatch_trace j.entry.pc, same.stack, same.key]
  have sp : (dispatched s).reg 2 = (dispatched t).reg 2 := by
    rw [h.entry.rejection.entry.dispatch.stack, j.entry.rejection.entry.dispatch.stack, same.stack]
  have pc := (ready_pc h v).trans (ready_pc j w).symm
  have prep : wrapperTrace (prepareOps.map Op.core) (dispatched s) =
      wrapperTrace (prepareOps.map Op.core) (dispatched t) := by
    apply linear_trace_agreement pc (by decide +kernel)
    rw [prepare_trace, prepare_trace, pc, sp]
  have args : wrapperTrace callMultiplyOps (prepareSite s) = wrapperTrace callMultiplyOps (prepareSite t) := by
    refine linear_trace_agreement ?_ (by decide +kernel) (by rw [arguments_trace, arguments_trace])
    change (execute prepareOps (dispatched s)).pc = (execute prepareOps (dispatched t)).pc
    rw [(prepare_control _).1, (prepare_control _).1, pc]
  unfold throughMultiply
  simp only [List.append_assoc]
  change wrapperTrace (dispatchOps ++ (prepareOps.map Op.core ++ callMultiplyOps)) s =
    wrapperTrace (dispatchOps ++ (prepareOps.map Op.core ++ callMultiplyOps)) t
  simp only [wrapperTrace_append, execute_dispatch, core_execution]
  rw [front, prep]
  exact congrArg (fun trace => wrapperTrace dispatchOps t ++
    (wrapperTrace (prepareOps.map Op.core) (dispatched t) ++ trace)) args

theorem affine_prefix_public {s t : CPU} (pc : s.pc = t.pc) :
    wrapperTrace throughAffine s = wrapperTrace throughAffine t :=
  linear_trace_agreement pc (by decide +kernel) (by
    change [[], [], []] = [[], [], []]
    rfl)

theorem publication_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (dst : s.reg 18 = t.reg 18) : wrapperTrace successExitOps s = wrapperTrace successExitOps t := by
  unfold successExitOps
  rw [wrapperTrace_append, wrapperTrace_append]
  apply congrArg₂ List.append
  · apply linear_trace_agreement pc (by decide +kernel)
    rw [publish_trace,publish_trace,sp,dst]
  · change wrapperTrace (closeFrame.map Op.core) (published s) =
      wrapperTrace (closeFrame.map Op.core) (published t)
    refine linear_trace_agreement ?_ (by decide +kernel) ?_
    · rw [(publish_effect s).pc,(publish_effect t).pc,pc]
    · rw [close_trace,close_trace,(publish_effect s).stack,(publish_effect t).stack,sp]

noncomputable def successObservation {base : Addr} {s : CPU} (proof : SuccessSerial base s) : List (List Access) :=
  (wrapperTrace throughMultiply s).map Prod.snd ++ proof.children.mulEvents ++
  (wrapperTrace throughAffine proof.children.mulOut).map Prod.snd ++
  proof.children.affineStates.trace proof.children.affineEntry.scoped ++
  (wrapperTrace successExitOps proof.children.affineOut).map Prod.snd

theorem multiply_entry_public {base : Addr} {s t : CPU} (h : MultiplyResources base s) (j : MultiplyResources base t)
    (same : PublicEntry s t) : Secp256k1PointMul.RISCV64.SamePublic h.raw.invocation.cpu j.raw.invocation.cpu := by
  have sp : (mulEntry s).reg 2 = (mulEntry t).reg 2 := by rw [h.stack,j.stack,same.stack]
  refine ⟨sp, ?_, ?_, ?_, h.continuation.trans j.continuation.symm⟩
  · change (mulEntry s).reg 10 = (mulEntry t).reg 10
    rw [h.output, j.output, sp]
  · change (mulEntry s).reg 11 = (mulEntry t).reg 11
    rw [h.scalarAddress, j.scalarAddress, sp]
  · change (mulEntry s).reg 12 = (mulEntry t).reg 12
    rw [h.sourceAddress, j.sourceAddress, h.scalarAddress, j.scalarAddress, sp]

theorem affine_entry_public {base : Addr} {s t : CPU} (l : SuccessSerial base s) (r : SuccessSerial base t)
    (same : PublicEntry s t) :
    Secp256k1PointAffine.RISCV64.SamePublic (enterAffine l.children.mulOut) (enterAffine r.children.mulOut) := by
  have left := affine_entry_effect (mul_return_pc l.mul l.children.mulResult)
  have right := affine_entry_effect (mul_return_pc r.mul r.children.mulResult)
  have sp : l.children.mulOut.reg 2 = r.children.mulOut.reg 2 := by
    rw [mul_return_stack l.mul l.children.mulResult, mul_return_stack r.mul r.children.mulResult, same.stack]
  exact ⟨left.1.trans right.1.symm,
    left.2.2.1.trans (sp.trans right.2.2.1.symm),
    left.2.2.2.1.trans (congrArg (· + 224#64) sp |>.trans right.2.2.2.1.symm),
    left.2.2.2.2.1.trans (congrArg (· + 128#64) sp |>.trans right.2.2.2.2.1.symm),
    left.2.1.trans right.2.1.symm⟩

theorem success_public {base : Addr} {s t : CPU} (h : BodyResources base s) (j : BodyResources base t)
    (same : PublicEntry s t) (valid : validScalar (privateValue s)) (valid' : validScalar (privateValue t))
    (left : SuccessSerial base s) (right : SuccessSerial base t) :
    successObservation left = successObservation right := by
  have a := multiply_prefix_public h j same valid valid'
  have m := left.children.mulTrace.public right.children.mulTrace (multiply_entry_public left.mul right.mul same)
  have p := affine_prefix_public ((mul_return_pc left.mul left.children.mulResult).trans
    (mul_return_pc right.mul right.children.mulResult).symm)
  have affinePublic := Secp256k1PointAffine.RISCV64.wrapper_public (affine_entry_public left right same)
  have lpc := left.children.affineResult.pc.trans
    (affine_entry_effect (mul_return_pc left.mul left.children.mulResult)).2.1
  have rpc := right.children.affineResult.pc.trans
    (affine_entry_effect (mul_return_pc right.mul right.children.mulResult)).2.1
  have tail := publication_public (lpc.trans rpc.symm)
    (left.publication.stack.trans ((congrArg (· - 400#64) same.stack).trans right.publication.stack.symm))
    (left.publication.output.trans (same.output.trans right.publication.output.symm))
  have b := left.children.affineStates.public_trace left.children.affineEntry.scoped right.children.affineEntry.scoped
    left.children.affinePointers right.children.affinePointers affinePublic
  unfold successObservation
  rw [a,m,p,b,tail]

def maxSteps := Secp256k1PointMul.RISCV64.instructionCount + Secp256k1PointAffine.RISCV64.stepBound + 257

theorem success_bound {base : Addr} {s : CPU} (proof : SuccessSerial base s) :
    (successObservation proof).length ≤ maxSteps := by
  have mul := proof.children.mulLength
  have affine := proof.children.affineStates.trace_bound proof.children.affineEntry.scoped
  have wrapper : throughMultiply.length + throughAffine.length + successExitOps.length ≤ 257 := by decide +kernel
  simp only [successObservation, List.length_append, List.length_map, wrapperTrace_length]
  unfold maxSteps
  omega

end Discv5.Imported.Secp256k1PublicKey.RISCV64
