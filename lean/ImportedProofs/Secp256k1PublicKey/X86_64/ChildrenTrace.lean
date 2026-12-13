import ImportedProofs.Secp256k1PublicKey.X86_64.Children
import ImportedProofs.Secp256k1PointMul.X86_64.Equal

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Secp256k1PointMul.X86_64 (SamePublic CallableTrace)
open Secp256k1PointAffine.X86_64 (PublicInputs leaq native_trace_public)

private theorem affine_args_public {s t : Cpu} (pc : s.rip = t.rip)
    (hs : s.ms = none) (ht : t.ms = none) :
    publicEvents affineArguments s = publicEvents affineArguments t := by
  simp only [affineArguments, publicEvents, leaq]
  rw [step_lea _ _ _ hs rfl, step_lea _ _ _ ht rfl]
  change [(s.rip, _, []), (s.rip + 8#64, _, [])] = [(t.rip, _, []), (t.rip + 8#64, _, [])]
  rw [pc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem ChildTrace.public {base : Val} {a b : Authority} {s t : Cpu} {left right : List Event}
    (hs : ChildTrace base a s left) (ht : ChildTrace base b t right)
    (pcS : s.rip = base + BitVec.ofNat 64 mulCall) (pcT : t.rip = base + BitVec.ofNat 64 mulCall)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (destination : s.regs.get .rdi = t.regs.get .rdi)
    (source : s.regs.get .rdx = t.regs.get .rdx)
    (scalar : s.regs.get .rsi = t.regs.get .rsi)
    (mulTarget : canonical (mulBase base) = true) (affineTarget : canonical (affineBase base) = true) :
    left = right := by
  have ml := mul_branch_effect liveS pcS mulTarget
  have mr := mul_branch_effect liveT pcT mulTarget
  have mulPublic : SamePublic hs.invocation ht.invocation := by
    constructor <;> rw [hs.invocationCPU, ht.invocationCPU]
    · exact ml.rsp.trans ((congrArg (· - 8#64) stack).trans mr.rsp.symm)
    · exact (ml.retained _ (by decide)).trans (source.trans (mr.retained _ (by decide)).symm)
    · exact (ml.retained _ (by decide)).trans (scalar.trans (mr.retained _ (by decide)).symm)
    · exact (ml.retained _ (by decide)).trans (destination.trans (mr.retained _ (by decide)).symm)
    · exact ml.returned.trans mr.returned.symm
  have mul := hs.product.public mulPublic ht.product
  have argsL := affine_arguments hs.productState hs.productLive
  have argsR := affine_arguments ht.productState ht.productLive
  have phaseL : (affineSite hs.productState).rip = base + BitVec.ofNat 64 affineCall := by
    rw [show (affineSite hs.productState).rip = _ from argsL.pc, hs.productPC]
    simp [affineCall, BitVec.add_assoc]
  have phaseR : (affineSite ht.productState).rip = base + BitVec.ofNat 64 affineCall := by
    rw [show (affineSite ht.productState).rip = _ from argsR.pc, ht.productPC]
    simp [affineCall, BitVec.add_assoc]
  have stk : hs.productState.regs.get .rsp = ht.productState.regs.get .rsp :=
    hs.productStack.trans (stack.trans ht.productStack.symm)
  have stAt : (affineSite hs.productState).regs.get .rsp = (affineSite ht.productState).regs.get .rsp :=
    argsL.stack.trans (stk.trans argsR.stack.symm)
  have la := affine_branch_effect (argsL.live.trans hs.productLive) phaseL affineTarget
  have ra := affine_branch_effect (argsR.live.trans ht.productLive) phaseR affineTarget
  have pair : PublicInputs (enterAffine hs.productState) (enterAffine ht.productState) :=
    ⟨la.pc.trans ra.pc.symm, la.rsp.trans ((congrArg (· - 8#64) stAt).trans ra.rsp.symm),
      (la.retained .rdi (by decide)).trans (argsL.dst.trans ((congrArg (· + 224#64) stk).trans
        (argsR.dst.symm.trans (ra.retained .rdi (by decide)).symm))),
      (la.retained .rsi (by decide)).trans (argsL.input.trans ((congrArg (· + 128#64) stk).trans
        (argsR.input.symm.trans (ra.retained .rsi (by decide)).symm))),
      la.returned.trans ra.returned.symm⟩
  have args := affine_args_public (hs.productPC.trans ht.productPC.symm) hs.productLive ht.productLive
  have first : callEvent mulBranch s = callEvent mulBranch t := by simp [callEvent, pcS, pcT, stack]
  have second : callEvent affineBranch (affineSite hs.productState) =
      callEvent affineBranch (affineSite ht.productState) := by simp [callEvent, phaseL, phaseR, stAt]
  rw [hs.shape, ht.shape, mul, args, first, second, native_trace_public hs.affineAdmission ht.affineAdmission pair]

end Discv5.Imported.Secp256k1PublicKey.X86_64
