import ImportedProofs.Secp256k1ECDH.ARM64.Publication

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PublicKey (validScalar)
open Secp256k1PointAffine.ARM64 (WrapperEntry)
open Discv5.DeriveKeys (Input)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation)
open Secp256k1PublicKey.ARM64 (MulResources)
open Secp256k1PointMul.ARM64 (SerialEffect instructionCount view scopeAt)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
attribute [local irreducible] mulEntry affineEntry instructionCount affineBound

def successBound := 120034 + 7 + instructionCount + 3 + affineBound

def AcceptedTrace (s u t : State) (events : List InstructionObservation) : Prop :=
  ∃ before body v after,
    ValidationTrace s u before ∧
    MulCall s.pc u (mulEntry u) ∧
    MulReturned (mulEntry u) v ∧
    AffineCall s.pc v (affineEntry v) ∧
    AffineReturned (affineEntry v) t ∧
    LinkedExecution (images s.pc) s before u ∧
    LinkedExecution (images s.pc) s ((before ++ mulEvents u) ++ body) v ∧
    LinkedExecution (images s.pc) s events t ∧
    events = (((before ++ mulEvents u) ++ body) ++ affineEvents v) ++ after ∧
    (∃ admitMul : MulResources (mulBase s.pc) (mulEntry u),
      SerialEffect admitMul.invocation body (view (scopeAt (mulBase s.pc) (mulEntry u)) v)) ∧
    (∃ admitAffine : WrapperEntry (affineEntry v), AffineTrace admitAffine after)

theorem Entry.success {s : State} {i : Input} {p}
    (h : Entry s) (pool : MulPool s)
    (exponent : (readLimbs s.mem (s.pc + 0x1a88#64)).value = Secp256k1PointAffine.inverseExponent)
    (order : readLimbs s.mem (s.pc + BitVec.ofNat 64 orderOffset) = orderLimbs)
    (peer : peerPoint s = i.lift) (lift : i.lift = some p)
    (key : (scalarWords s).value = i.scalar) (valid : validScalar i.scalar) :
    ∃ u t events, LinkedExecution (images s.pc) s events t ∧ ReadyToPublish s u t i ∧
      AcceptedTrace s u t events ∧ events.length ≤ successBound := by
  obtain ⟨u, before, path, trace, bound⟩ := h.validated order
  have point := peer.trans lift
  have accepted : (peerPoint s).isSome = true := by rw [point]; rfl
  have good : validScalar (scalarWords s).value := key.symm ▸ valid
  have state := (trace.accepted accepted good).2
  obtain ⟨setup, setupCount, call⟩ := h.prepare trace path accepted good
  let admitMul := h.mulAdmission pool trace state call point setup
  obtain ⟨body, v, ran, ticks, returned, mulTrace⟩ := multiply admitMul
  have product := mul_result h trace state call point returned
  have pathToArgs := setup.append ran
  obtain ⟨args, count, jump⟩ := affine_replay product.pc product.live (pathToArgs.keeps_code (h.code .wrapper))
  have entered := pathToArgs.append args
  have admitted := h.affineAdmission pool product jump entered exponent
  obtain ⟨after, t, last, limit, ret, affTrace⟩ := convert jump.pc admitted
  have ready := ready_to_publish h product jump ret lift key valid
  refine ⟨u, t, (((before ++ mulEvents u) ++ body) ++ affineEvents v) ++ after,
    entered.append last, ready, ⟨before, body, v, after, trace, call, returned, jump, ret,
      path, pathToArgs, entered.append last, rfl, ⟨admitMul, mulTrace⟩, admitted, affTrace⟩, ?_⟩
  simp only [List.length_append, setupCount, ticks, count, successBound]
  omega

end Discv5.Imported.Secp256k1ECDH.ARM64
