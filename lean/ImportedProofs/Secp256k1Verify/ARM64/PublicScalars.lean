import ImportedProofs.Secp256k1Verify.ARM64.PublicCalls
import ImportedProofs.Secp256k1Verify.ARM64.ComputeScalars
import Proofs.P256ModMul.ARMTrace
import Proofs.P256ModPow.ARMPublicCall

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

private theorem multiplyTrace_public {site : Site} {base : Word} {s t : State}
    (kind : site.child = .mul) (pcS : s.pc = base + BitVec.ofNat 64 site.argumentOffset)
    (pcT : t.pc = base + BitVec.ofNat 64 site.argumentOffset)
    (stack : s.sp = t.sp) (modulus : s.readReg64 .x26 = t.readReg64 .x26)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    {a b : List InstructionObservation}
    (left : MultiplyTrace site base s a) (right : MultiplyTrace site base t b) : a = b := by
  obtain ⟨_, wa, rfl⟩ := left
  obtain ⟨_, wb, rfl⟩ := right
  have ra := site.operands base s pcS
  have rb := site.operands base t pcT
  have arg : PublicRegisters Crypto.P256.ModMul.ARM64.publicArgs (site.enter s) (site.enter t) := by
    refine ⟨ra.pc.trans rb.pc.symm, ra.stack.trans (stack.trans rb.stack.symm), ?_⟩
    intro r member
    simp only [Crypto.P256.ModMul.ARM64.publicArgs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact ra.destination.trans ((congrArg (· + BitVec.ofNat 64 site.destination) stack).trans rb.destination.symm)
    · exact ra.first.trans ((congrArg (· + BitVec.ofNat 64 site.operand) stack).trans rb.first.symm)
    · rw [ra.second, rb.second, kind, stack]
    · rw [ra.modulus, rb.modulus, kind, modulus]
    · exact ra.lr.trans rb.lr.symm
  exact congrArg₂ List.append (site.public_entry pcS pcT stack liveS liveT)
    (Crypto.P256.ModMul.ARM64.public_trace wa wb arg)

private theorem powersTrace_public {base : Word} {s t : State}
    (pcS : s.pc = base + 0x1cc#64) (pcT : t.pc = base + 0x1cc#64)
    (stack : s.sp = t.sp) (modulus : s.readReg64 .x26 = t.readReg64 .x26)
    (exp : (readLimbs s.mem (s.pc + 0x120c#64)).value = (readLimbs t.mem (t.pc + 0x120c#64)).value)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    {a b : List InstructionObservation} (left : PowerTrace base s a) (right : PowerTrace base t b) : a = b := by
  obtain ⟨ca, ga, rfl⟩ := left
  obtain ⟨cb, gb, rfl⟩ := right
  have ra := Site.inverse.operands base s pcS
  have rb := Site.inverse.operands base t pcT
  have common : Crypto.P256.ModPow.ARM64.SamePublic ca cb := by
    constructor
    · rw [ga, gb]
      refine ⟨ra.pc.trans rb.pc.symm, ra.stack.trans (stack.trans rb.stack.symm), ?_⟩
      intro r member
      simp only [Crypto.P256.ModPow.ARM64.entryRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact ra.destination.trans ((congrArg (· + 640#64) stack).trans rb.destination.symm)
      · exact ra.first.trans ((congrArg (· + 736#64) stack).trans rb.first.symm)
      · exact ra.second.trans rb.second.symm
      · exact ra.modulus.trans (modulus.trans rb.modulus.symm)
    · rw [ga, gb]
      exact ra.lr.trans rb.lr.symm
    · rw [ga, gb]
      change
        (readLimbs (scopedState (orderPowerScope base s) (Site.inverse.enter s)).mem
          ((Site.inverse.enter s).readReg64 .x2)).value =
        (readLimbs (scopedState (orderPowerScope base t) (Site.inverse.enter t)).mem
          ((Site.inverse.enter t).readReg64 .x2)).value
      rw [scoped_limbs, scoped_limbs, ra.memory, rb.memory, ra.second, rb.second]
      have offsetS : s.pc + 0x120c#64 = base + BitVec.ofNat 64 inverseExponentOffset := by
        rw [pcS, BitVec.add_assoc]
        rfl
      have offsetT : t.pc + 0x120c#64 = base + BitVec.ofNat 64 inverseExponentOffset := by
        rw [pcT, BitVec.add_assoc]
        rfl
      rw [offsetS, offsetT] at exp
      exact exp
  exact congrArg₂ List.append (Site.inverse.public_entry pcS pcT stack liveS liveT)
    (Crypto.P256.ModPow.ARM64.Invocation.public_trace common)

theorem ScalarCallTrace.public_trace {s t : State} (samePC : s.pc = t.pc) (sameSP : s.sp = t.sp)
    {site : Site} {a b : List InstructionObservation}
    (left : ScalarCallTrace s site a) (right : ScalarCallTrace t site b) : a = b := by
  cases left with
  | multiply k pc sp live mod path =>
    cases right with
    | multiply _ pc' sp' live' mod' path' =>
      rw [← samePC] at pc' mod' path'
      rw [← sameSP] at sp'
      exact multiplyTrace_public k pc pc' (sp.trans sp'.symm) (mod.trans mod'.symm) live live' path path'
    | inverse => cases k
  | inverse pc sp live mod exp path =>
    cases right with
    | multiply k => cases k
    | inverse pc' sp' live' mod' exp' path' =>
      rw [← samePC] at pc' mod' path'
      rw [← sameSP] at sp'
      exact powersTrace_public pc pc' (sp.trans sp'.symm) (mod.trans mod'.symm) (exp.trans exp'.symm)
        live live' path path'

theorem ScalarCallsTrace.public_trace {s t : State} (samePC : s.pc = t.pc) (sameSP : s.sp = t.sp)
    {sites : List Site} {a b : List InstructionObservation}
    (left : ScalarCallsTrace s sites a) (right : ScalarCallsTrace t sites b) : a = b := by
  induction left generalizing b with
  | nil => cases right; rfl
  | cons front tail ih =>
    cases right with
    | cons front' tail' => exact congrArg₂ List.append (front.public_trace samePC sameSP front') (ih tail')

end Discv5.Imported.Secp256k1Verify.ARM64
