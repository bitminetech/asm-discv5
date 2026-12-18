import ImportedProofs.Secp256k1ECDH.RISCV64.Publication

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Secp256k1PublicKey (validScalar)
open Secp256k1PointAffine.RISCV64 (WrapperEntry)
open Discv5.DeriveKeys (Input)
open Crypto.RISCV64 (Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Secp256k1LiftX.RISCV64 (stepBound)
open Secp256k1PublicKey.RISCV64 (RawMultiply)
open Secp256k1PointMul.RISCV64 (CallableTrace instructionCount fetchRegion)
open Secp256k1PointAffine.RISCV64 (codeRegion)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
attribute [local irreducible] mulEntry affineEntry instructionCount affineBound

def successBound := stepBound + 134 + 8 + instructionCount + 3 + affineBound

def AcceptedTrace (s u t : CPU) (events : List (List Access)) : Prop :=
  ∃ before body v after,
    ValidationTrace s u before ∧
    MulCall s.pc u (mulEntry u) ∧
    MulReturned (mulEntry u) v ∧
    AffineCall s.pc v (affineEntry v) ∧
    AffineReturned (affineEntry v) t ∧
    Replay (part (s.pc + 0x1ba#64) setupBytes) u (observations setupOps u) (mulEntry u) ∧
    Replay (images s.pc) (mulEntry u) body v ∧
    Replay (part (s.pc + 0x1cc#64) affineBytes) v (observations affineOps v) (affineEntry v) ∧
    Replay (images s.pc) (affineEntry v) after t ∧
    events = (((before ++ observations setupOps u) ++ body) ++ observations affineOps v) ++ after ∧
    (∃ admitMul : RawMultiply (mulBase s.pc) (mulEntry u),
      CallableTrace admitMul.invocation body) ∧
    (∃ admitAffine : WrapperEntry (affineEntry v), AffineTrace admitAffine after)

theorem Entry.success {s : CPU} {i : Input} {p}
    (h : Entry s) (pool : MulPool s)
    (table : LiftTable s) (text : Text s.pc instructions s)
    (liftFetch : ∀ r, s.mem.canExec (Secp256k1LiftX.RISCV64.fetchRegion (s.pc + 0x16f0#64) r).base
      (Secp256k1LiftX.RISCV64.fetchRegion (s.pc + 0x16f0#64) r).bytes = true)
    (mulFetch : ∀ r, s.mem.canExec (fetchRegion (mulBase s.pc) r).base
      (fetchRegion (mulBase s.pc) r).bytes = true)
    (affineFetch : ∀ r, s.mem.canExec (codeRegion (affineBase s.pc) r).base
      (codeRegion (affineBase s.pc) r).bytes = true)
    (exponent : (readLimbs s.mem (s.pc + 0x28a8#64)).value = Secp256k1PointAffine.inverseExponent)
    (order : (readLimbs s.mem (s.pc + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order)
    (peer : peerPoint s = i.lift) (lift : i.lift = some p)
    (key : (scalarWords s).value = i.scalar) (valid : validScalar i.scalar) :
    ∃ u t events, Progress s t ∧ ReadyToPublish s u t i ∧
      AcceptedTrace s u t events ∧ events.length ≤ successBound := by
  obtain ⟨u, before, trace, bound⟩ := h.validated table liftFetch text order
  have point := peer.trans lift
  have accepted : (peerPoint s).isSome = true := by rw [point]; rfl
  have good : validScalar (scalarWords s).value := key.symm ▸ valid
  have state := (trace.accepted accepted good).2
  obtain ⟨setup, setupCount, call⟩ := h.prepare trace text accepted good
  let admitMul := h.mulAdmission pool trace state call point setup mulFetch
  obtain ⟨body, v, ran, ticks, returned, mulTrace⟩ := multiply admitMul
  have product := mul_result h trace state call point returned
  have progress := ((trace.progress h text).advance setup).advance ran
  obtain ⟨args, count, jump⟩ := affine_setup product.pc progress.wrapper
  have entered := progress.advance args
  have admitted := h.affineAdmission pool product jump entered affineFetch exponent
  obtain ⟨after, t, last, limit, ret, affTrace⟩ := convert jump.pc admitted
  have ready := ready_to_publish h product jump ret lift key valid
  refine ⟨u, t, (((before ++ observations setupOps u) ++ body) ++ observations affineOps v) ++ after,
    entered.advance last, ready, ⟨before, body, v, after, trace, call, returned, jump, ret,
      setup, ran, args, last, rfl, ⟨admitMul, mulTrace⟩, admitted, affTrace⟩, ?_⟩
  simp only [List.length_append, setupCount, ticks, count, successBound]
  omega

end Discv5.Imported.Secp256k1ECDH.RISCV64
