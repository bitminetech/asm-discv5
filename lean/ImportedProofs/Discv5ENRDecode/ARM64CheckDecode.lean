import ImportedProofs.Discv5ENRDecode.ARM64CheckSetup

namespace Discv5.ENRDecode.ARM64.Check

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1 Crypto.Secp256k1.Verify.ARM64
open Discv5.IDVerify.Supplier.ARM64
open Curve (after take_span)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

variable {b : BitVec 64} {s t u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

structure Data (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) (b : BitVec 64)
    (s : State) : Prop where
  key : availableSpan mark known (s.readReg64 .x0) 33
  table : availableSpan mark known (primePool b) 464
  signature : availableSpan mark known (s.readReg64 .x2) 64
  digest : availableSpan mark known (s.readReg64 .x1) 32

theorem Data.later (d : Data mark known b s) (tr : List InstructionObservation) :
    Data mark (after known tr) b s :=
  ⟨availableSpan_after d.key _,availableSpan_after d.table _,availableSpan_after d.signature _,
    availableSpan_after d.digest _⟩

theorem Data.lift (d : Data mark known b s) (h : DecodeStart b s) :
    Curve.Data mark known (liftBase b) (liftStart s) := by
  constructor
  · rw [h.input]; exact d.key
  · rw [lift_modulus]; exact take_span d.table 0 104 (by decide)
  · rw [lift_seven]; exact take_span d.table 304 32 (by decide)
  · rw [lift_power]; exact take_span d.table 368 32 (by decide)

attribute [local irreducible] initialKey request framed tested expected entrance runDecoded decodedEvents liftStart

theorem decode (h : DecodeStart b s) (d : Data mark known b s) :
    ∃ t ev, Decoded b s ev t ∧ ReplayReady mark known (ev.map observationAccesses) ∧
      (LiftX.lift (initialKey s) ≠ none → availableSpan mark (after known ev) (localSP s + 0#64) 96) := by
  obtain ⟨u,tr,path,obs,r⟩ := h.child.body
  obtain ⟨endA,ret⟩ := h.child.exit_path path r
  obtain ⟨ok,wrote⟩ := Curve.returned_access h.child (d.lift h) obs path r
  refine ⟨_,_,⟨h,path.append endA,⟨u,r,ret⟩,?_⟩,ok,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add obs.bound (Nat.le_of_eq (Crypto.HMACSHA256.ARM64.decodedEvents_length LiftX.ARM64.leave u))
  · intro yes
    rw [h.output] at wrote
    apply wrote
    rw [h.key]
    change (LiftX.lift (initialKey s)).map PointAdd.encode ≠ none
    cases eq : LiftX.lift (initialKey s)
    · exact (yes eq).elim
    · simp

theorem decision (z : Site b s) (c : Crossing b s t) (d : Data mark known b s)
    (key : LiftX.lift (initialKey s) ≠ none → availableSpan mark known (localSP s + 0#64) 96) :
    ∃ u ev, Decision b t (request s) (LiftX.lift (initialKey s)) ev u ∧
      ReplayReady mark known (ev.map observationAccesses) := by
  cases eq : LiftX.lift (initialKey s) with
  | none => exact ⟨_,_,.invalid rfl,by simp [ReplayReady]⟩
  | some q =>
    have a : SourceData mark known b (request s) t := by
      unfold request
      exact ⟨d.table,d.signature,d.digest,by rw [c.stack]; exact key (by rw [eq]; simp)⟩
    obtain ⟨_,_,p,ok⟩ := compute z (c.accept eq) a
    exact ⟨_,_,.valid rfl p,ok⟩

end Discv5.ENRDecode.ARM64.Check
