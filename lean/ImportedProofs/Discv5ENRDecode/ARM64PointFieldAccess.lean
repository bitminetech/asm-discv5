import ImportedProofs.Discv5ENRDecode.ARM64FieldAccess
import ImportedProofs.Discv5ENRDecode.ARM64PowLoopAccess
import ImportedProofs.Secp256k1PointDouble.ARM64.Child

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldCode)
open Discv5.Imported.Secp256k1PointDouble (Operation)
open Discv5.Imported.Secp256k1PointDouble.ARM64 (childCode)

def projectiveFieldOperation : Operation → FieldOp
  | .mul => .mul
  | .add => .add
  | .sub => .sub

theorem projectiveFieldAccess {child : State} {op : Operation}
    {opening : List InstructionObservation} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (prefixReady : ReplayReady paint known (opening.map observationAccesses))
    (left : availableSpan paint known (child.readReg64 .x1) 32)
    (right : availableSpan paint known (child.readReg64 .x2) 32)
    (table : availableSpan paint known (child.readReg64 .x3) 40) :
    let trace := opening ++ decodedEvents (childCode op) child
    ReplayReady paint known (trace.map observationAccesses) ∧
    ∀ i < 32, replayWritten known (trace.map observationAccesses) (child.readReg64 .x0 + BitVec.ofNat 64 i) := by
  obtain ⟨reads, writes⟩ := fieldLeafReady (projectiveFieldOperation op) child paint
    (replayWritten known (opening.map observationAccesses)) (by
      intro r i positive arg fit marked
      have reg : r = 1#5 ∨ r = 2#5 ∨ r = 3#5 := by bv_omega
      rcases reg with rfl | rfl | rfl
      · exact (availableSpan_after left _) i (by cases op <;> exact fit) marked
      · exact (availableSpan_after right _) i (by cases op <;> exact fit) marked
      · exact (availableSpan_after table _) i (by
          cases op <;> simp [fieldOperandBytes, projectiveFieldOperation] at fit <;> omega) marked)
  have same : fieldCode (projectiveFieldOperation op) = childCode op := by cases op <;> rfl
  rw [same] at reads writes
  change ReplayReady paint known ((opening ++ decodedEvents (childCode op) child).map observationAccesses) ∧ _
  simp only [List.map_append, replayReady_append, replayWritten_append]
  exact ⟨⟨prefixReady, reads⟩, writes⟩

def pointStageSlots (slots : List Nat) (left right : Option Nat) : Bool :=
  left.elim true (slots.contains ·) && right.elim true (slots.contains ·)

end Discv5.ENRDecode.ARM64
