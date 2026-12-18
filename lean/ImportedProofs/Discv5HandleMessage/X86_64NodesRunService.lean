import ImportedProofs.Discv5HandleMessage.X86_64NodesGateEntry
import ImportedProofs.Discv5HandleMessage.X86_64Service

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)
open Discv5.NodeAdd.X86_64 (continuation)
open Discv5.NodeAdd.X86_64 (Access)
open Bucket.X86_64 (read_write_word)
open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
open LookupAdvance (lookupArea)
open OnPong (Compatible privateByte)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage.X86_64 (Service Certified)

def dispatchService (auth : MsgFinish.X86_64.Authority) (l : Layout) (i : Input)
    (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu)
    (c : Driver l i d code initial) :
    Service (List Event) where
  entry := Boundary auth c
  run := Execution c
  steps := fun es => (es.map Event.steps).sum
  bound := ∀ es v, Execution c es v → es.length ≤ 5143 ∧ Budget c (es.map Event.steps).sum
  result := fun es v =>
      Result l i d code (byteView initial.mem) (byteView v.mem) ∧ Settlement auth c es v
  safe := fun es v =>
      Protected auth c es v
  isolated := fun es v =>
      RaceFree auth c es v
  effects := fun es v =>
      Settlement auth c es v

theorem dispatch_certified (auth : MsgFinish.X86_64.Authority) (l : Layout) (i : Input)
    (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu)
    (c : Driver l i d code initial) :
    Certified code initial (dispatchService auth l i d code initial c) := by
  have proof := HandleMessage.X86_64.links.nodes
  constructor
  · exact proof.termination l i d code initial auth c
  intro ready es v path
  have abi := proof.abi l i d code initial auth c ready es v path
  have free := proof.concurrency l i d code initial auth c ready es v path
  exact ⟨proof.reference l i d code initial auth c ready es v path,
    proof.memorySafety.2 l i d code initial auth c ready es v path,
    free,proof.effects l i d code initial auth c ready es v path,
    ⟨abi.pc,abi.sp,abi.running,abi.saved,abi.fixed⟩,free.text⟩

end Discv5.OnNodes.X86_64
