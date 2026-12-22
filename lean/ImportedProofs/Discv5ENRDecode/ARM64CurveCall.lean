import ImportedProofs.Discv5ENRDecode.ARM64PowAccess
import Proofs.Secp256k1Decompress.ARMEqual

namespace Discv5.ENRDecode.ARM64.Curve

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Secp256k1.LiftX Crypto.Secp256k1.LiftX.ARM64

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {b : BitVec 64} {s u v : State} {paint : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation} {i : CallIndex}

abbrev Span (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) (s : State) (q : Slot) :=
  availableSpan paint known ((work s).slot q).base 32

abbrev after (known : BitVec 64 → Prop) (events : List InstructionObservation) :=
  replayWritten known (events.map observationAccesses)

structure Arguments (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (b : BitVec 64) (s : State) (i : CallIndex) : Prop where
  left : Span paint known s (plan i).left
  right : availableSpan paint known ((storage b s).operand (plan i).right).base 32
  table : availableSpan paint known (modulusTable b).base 72

theorem Arguments.after (a : Arguments paint known b s i) (events : List InstructionObservation) :
    Arguments paint (Curve.after known events) b s i :=
  ⟨availableSpan_after a.left _,availableSpan_after a.right _,availableSpan_after a.table _⟩

theorem body_access (a : Arguments paint known b s i) (args : Addresses b s v i)
    (path : Body b i v es) :
    ReplayReady paint known (es.map observationAccesses) ∧ Span paint (after known es) s (plan i).result := by
  have left := a.left
  have right := a.right
  have table := a.table
  unfold Span at left
  rw [← args.left] at left
  rw [← args.right] at right
  rw [← args.table] at table
  unfold Span
  rw [← args.result]
  cases path with
  | field op _ _ =>
    have fitting : (match op with | .mul => 40 | _ => 32) ≤ 72 := by cases op <;> decide
    obtain ⟨ready,writes⟩ := fieldLeafReady op v paint known left right
      (fun j h => table j (Nat.lt_of_lt_of_le h fitting))
    have eq : Crypto.P256.PointLoad.ARM64.fieldCode op =
        Crypto.Secp256k1.PointAdd.ARM64.fieldCode op := by cases op <;> rfl
    rw [eq] at ready writes
    exact ⟨ready,fun j hj _ => writes j hj⟩
  | power child _ cpu _ =>
    obtain ⟨ready,writes⟩ := powInvocationReady child paint known
      (by rw [cpu]; exact left) (by rw [cpu]; exact right) (by rw [cpu]; exact table)
    rw [cpu] at writes
    exact ⟨ready,fun j hj _ => writes j hj⟩

theorem entry_ready (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) (i : CallIndex) (s : State) :
    ReplayReady paint known ((entryTrace i s).map observationAccesses) := by
  apply keccakReadyNoReads
  intro e member
  rcases List.mem_append.mp member with arg | call
  · have h : ∀ j : CallIndex, (callArguments j).all wrapperNoRead = true := by decide +kernel
    exact wrapperNoRead_events (h i) s e arg
  · rw [List.mem_singleton.mp call]
    rfl

theorem call_access (a : Arguments paint known b s i) (path : CallEvents b s i es) :
    ReplayReady paint known (es.map observationAccesses) ∧ Span paint (after known es) s (plan i).result := by
  obtain ⟨u,v,_,_,engine,pc,entered,_,body,rfl⟩ := path
  have arg := engine.regs.addresses i pc entered
  have result := body_access (a.after (entryTrace i u)) arg body
  unfold after
  rw [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨entry_ready _ _ _ _,result.1⟩,result.2⟩

end Discv5.ENRDecode.ARM64.Curve
