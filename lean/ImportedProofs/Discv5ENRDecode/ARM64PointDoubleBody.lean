import ImportedProofs.Discv5ENRDecode.ARM64ExpandLift
import Proofs.Secp256k1Verify.ARMEqual

namespace Discv5.ENRDecode.ARM64.PointDouble

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointDouble Crypto.Secp256k1.PointDouble.ARM64
open Curve (after take_span)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

variable {b : BitVec 64} {s t u : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

abbrev Has (m : BitVec 64 → Bool) (k : BitVec 64 → Prop) (s : State) (i : Slot) :=
  availableSpan m k (argumentAddress s i) 32

private theorem args_no_read (i : CallIndex) :
    (arguments (operation i)).all wrapperNoRead = true :=
  (by decide +kernel : ∀ j : CallIndex, (arguments (operation j)).all wrapperNoRead = true) i

private theorem field_access (i : CallIndex) (s : State)
    (left : Has mark known s (operation i).left)
    (right : Has mark known s (operation i).right)
    (pool : availableSpan mark known (s.readReg64 .x28) 40) :
    ReplayReady mark known ((fieldEvents i s).map observationAccesses) ∧
    Has mark (after known (fieldEvents i s)) s (operation i).dst := by
  let front := decodedEvents (arguments (operation i)) s ++ [instructionObservation (jump i) (argumentsRun i s)]
  have start : ReplayReady mark known (front.map observationAccesses) := by
    apply keccakReadyNoReads
    intro e mem
    rcases List.mem_append.mp mem with a | call
    · exact wrapperNoRead_events (args_no_read i) s e a
    · rw [List.mem_singleton.mp call]
      rfl
  have p := prepare (operation i) s
  have l : (entered i s).readReg64 .x0 = argumentAddress s (operation i).left := p.left
  have r : (entered i s).readReg64 .x1 = argumentAddress s (operation i).right := p.right
  have m : (entered i s).readReg64 .x2 = s.readReg64 .x28 := p.modulus
  have out : (entered i s).readReg64 .x3 = argumentAddress s (operation i).dst := p.output
  obtain ⟨ready,w⟩ := fieldLeafReady (operation i).kind (entered i s) mark (after known front)
    (by rw [l]; exact availableSpan_after left _)
    (by rw [r]; exact availableSpan_after right _)
    (by
      rw [m]
      apply availableSpan_after
      intro j hj
      apply pool
      cases h : (operation i).kind <;> rw [h] at hj <;> exact Nat.lt_of_lt_of_le hj (by decide))
  have same : Crypto.P256.PointLoad.ARM64.fieldCode (operation i).kind = fieldCode (operation i).kind := by
    cases (operation i).kind <;> rfl
  rw [same] at ready w
  rw [out] at w
  unfold fieldEvents after
  rw [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨start,ready⟩,fun j hj _ => w j hj⟩

theorem walk {indices : List CallIndex} {slots : List Slot}
    (run : CallSequence b indices s es t)
    (order : readsInitialized slots (indices.map operation) = true)
    (initialized : ∀ j ∈ slots, Has mark known s j)
    (table : availableSpan mark known (s.readReg64 .x28) 40) :
    ReplayReady mark known (es.map observationAccesses) ∧
    ∀ j ∈ ([6,7,8] : List Slot), Has mark (after known es) t j := by
  induction run generalizing known slots with
  | nil =>
    simp only [List.map_nil,readsInitialized,List.all_eq_true,decide_eq_true_eq] at order
    exact ⟨True.intro,fun j h => initialized j (order j h)⟩
  | @cons i rest s t events words _ _ _ result _ ih =>
    simp only [List.map_cons,readsInitialized,Bool.and_eq_true,decide_eq_true_eq] at order
    obtain ⟨⟨⟨l,r⟩,_⟩,tail⟩ := order
    obtain ⟨ready,wrote⟩ := field_access i s (initialized _ l) (initialized _ r) table
    have next : ∀ j ∈ (operation i).dst :: slots,
        Has mark (after known (fieldEvents i s)) (performed i s) j := by
      intro j mem
      unfold Has argumentAddress
      rw [result.stack,result.coefficientAddress]
      rcases List.mem_cons.mp mem with rfl | h
      · exact wrote
      · exact availableSpan_after (initialized j h) _
    obtain ⟨later,outputs⟩ := ih tail next
      (by rw [result.modulusAddress]; exact availableSpan_after table _)
    unfold after
    rw [List.map_append,replayReady_append,replayWritten_append]
    exact ⟨⟨ready,later⟩,outputs⟩

end Discv5.ENRDecode.ARM64.PointDouble
