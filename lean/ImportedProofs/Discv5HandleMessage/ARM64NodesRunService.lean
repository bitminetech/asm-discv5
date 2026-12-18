import ImportedProofs.Discv5HandleMessage.ARM64NodesGateEntry
import ImportedProofs.Discv5HandleMessage.ARM64Service

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (continuation)
open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)
open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
open LookupAdvance (lookupArea)
open OnPong (Compatible privateByte)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage.ARM64 (Service Certified)

def dispatchService (l : Layout) (i : Input)
    (d : SendMessage.Input) (code : Address → Prop) (initial : State)
    (c : Driver l i d code initial) :
    Service (List Event) where
  entry := Boundary c
  run := Execution c
  steps := fun es => (es.map Event.steps).sum
  bound := ∀ es v, Execution c es v → es.length ≤ 5143 ∧ Budget c (es.map Event.steps).sum
  result := fun es v =>
      Result l i d code initial.mem v.mem ∧ Settlement c es v
  safe := fun es v =>
      Protected c es v
  isolated := fun es v =>
      RaceFree c es v
  effects := fun es v =>
      Settlement c es v

theorem dispatch_certified (l : Layout) (i : Input)
    (d : SendMessage.Input) (code : Address → Prop) (initial : State)
    (c : Driver l i d code initial) :
    Certified code initial (dispatchService l i d code initial c) := by
  have proof := HandleMessage.ARM64.links.nodes
  constructor
  · exact proof.termination l i d code initial c
  intro ready es v path
  have abi := proof.abi l i d code initial c ready es v path
  have free := proof.concurrency l i d code initial c ready es v path
  exact ⟨proof.reference l i d code initial c ready es v path,
    proof.memorySafety.2 l i d code initial c ready es v path,
    free,proof.effects l i d code initial c ready es v path,
    ⟨abi.pc,abi.sp,abi.running,abi.saved,abi.fixed⟩,free.text⟩

end Discv5.OnNodes.ARM64
