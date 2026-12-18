import ImportedProofs.Secp256k1ECDH.ARM64.AffineAdmission
import ImportedProofs.Secp256k1PointAffine.ARM64.Baseline
import ImportedProofs.Secp256k1PublicKey.ARM64.AffineCall

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointAffine.ARM64 (WrapperEntry callStack callInput callOutput)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation)
open Secp256k1PublicKey.ARM64 (affine_admission_view)
open Secp256k1PointAffine.ARM64 (FunctionalStages trace trace_length)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
attribute [local irreducible] Secp256k1PointAffine.affine

structure AffineReturned (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = s.sp
  dest : t.readReg64 .x20 = s.readReg64 .x20
  live : t.status = .Running
  frame : ∀ p, ¬ (callStack s).Contains p → ¬ (callOutput s).Contains p →
    t.mem.cells p = s.mem.cells p
  coordinates : ((readLimbs t.mem (callOutput s).base).value,
      (readLimbs t.mem ((callOutput s).base + 32#64)).value) =
    Secp256k1PointAffine.affine (readLimbs s.mem (callInput s).base).value
      (readLimbs s.mem ((callInput s).base + 32#64)).value
      (readLimbs s.mem ((callInput s).base + 64#64)).value

def affineBound := 116670

def AffineTrace {s : State} (h : WrapperEntry s)
    (events : List InstructionObservation) : Prop :=
  ∃ stages : FunctionalStages (affine_admission_view h),
    events = trace (affine_admission_view h).prefix stages.first.out

theorem convert {base : Word} {s : State} (pc : s.pc = affineBase base)
    (h : WrapperEntry s) :
    ∃ events t, LinkedExecution (images base) s events t ∧
      events.length ≤ affineBound ∧ AffineReturned s t ∧ AffineTrace h events := by
  have restricted := affine_admission_view h
  obtain ⟨stages⟩ := restricted.functionalStages
  obtain ⟨out, done⟩ := Secp256k1PublicKey.ARM64.affine_replay restricted stages
  have path := done.run
  rw [pc] at path
  have dest : out.readReg64 .x20 = s.readReg64 .x20 := done.returned.preserved ⟨3, by decide⟩
  exact ⟨_, out, embed_affine path, trace_length restricted.prefix stages.first.out,
    ⟨done.returned.pc, done.returned.stack, dest, done.returned.live,
      fun p st dst => done.frame p (fun hit => hit.elim st dst), done.output⟩, stages, rfl⟩

end Discv5.Imported.Secp256k1ECDH.ARM64
