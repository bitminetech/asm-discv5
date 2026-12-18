import ImportedProofs.Secp256k1ECDH.X86_64.Publication

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PublicKey (validScalar)
open Secp256k1PointAffine.X86_64 (WrapperEntry)
open Discv5.DeriveKeys (Input)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Secp256k1LiftX.X86_64 (maxSteps)
open Secp256k1PointMul.X86_64 (CallableTrace instructionCount Invocation)
open Secp256k1PointAffine.X86_64 (AuthorityWithin)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
attribute [local irreducible] mulEntry affineEntry instructionCount affineBound

def successBound := maxSteps + 40 + 8 + instructionCount + 3 + affineBound

def AcceptedTrace (s u t : Cpu) (a : Authority) (events : List Event) : Prop :=
  ∃ before body v after,
    ValidationTrace s a u before ∧
    MulCall s.rip u (mulEntry u) ∧
    MulReturned (mulEntry u) v ∧
    AffineCall s.rip v (affineEntry v) ∧
    AffineReturned (affineEntry v) t ∧
    events = (((before ++ mulEvents u) ++ body) ++ affineEvents v) ++ after ∧
    (∃ admitMul : { inv : Invocation (mulBase s.rip) // inv.cpu = mulEntry u ∧ AuthorityWithin inv.authority a },
      CallableTrace admitMul.val body) ∧
    (∃ admitAffine : WrapperEntry (affineEntry v) a, AffineTrace admitAffine after)

theorem Entry.success {s : Cpu} {a : Authority} {i : Input} {p}
    (h : Entry s a) (pool : MulPool s)
    (rights : ScopedAuthority (scope s) a)
    (order : (readLimbs s.mem (s.rip + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order)
    (peer : peerPoint s = i.lift) (lift : i.lift = some p)
    (key : (scalarWords s).value = i.scalar) (valid : validScalar i.scalar) :
    ∃ u t events, LinkedReplay (familyAt s.rip) a s events t ∧ ReadyToPublish s u t i ∧
      AcceptedTrace s u t a events ∧ events.length ≤ successBound := by
  obtain ⟨u, before, path, trace, bound⟩ := h.validated rights order
  have point := peer.trans lift
  have accepted : (peerPoint s).isSome = true := by rw [point]; rfl
  have good : validScalar (scalarWords s).value := key.symm ▸ valid
  have state := (trace.accepted accepted good).2
  obtain ⟨setup, setupCount, call⟩ := h.prepare trace path accepted good
  let admitMul := h.mulAdmission pool trace state call point setup
  obtain ⟨body, v, ran, ticks, returned, mulTrace⟩ := multiply admitMul
  have product := mul_result h trace state call point returned
  have pathToArgs := setup.append ran
  obtain ⟨args, count, jump⟩ := affine_replay h product pathToArgs
  have entered := pathToArgs.append args
  have admitted := h.affineAdmission pool product jump entered
  obtain ⟨after, t, last, limit, ret, affTrace⟩ := convert jump.pc admitted
  have ready := ready_to_publish h product jump ret lift key valid
  refine ⟨u, t, (((before ++ mulEvents u) ++ body) ++ affineEvents v) ++ after,
    entered.append last, ready, ⟨before, body, v, after, trace, call, returned, jump, ret,
      rfl, ⟨admitMul, mulTrace⟩, admitted, affTrace⟩, ?_⟩
  simp only [List.length_append, setupCount, ticks, count, successBound]
  omega

end Discv5.Imported.Secp256k1ECDH.X86_64
