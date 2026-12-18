import ImportedProofs.Discv5HandleMessage.RISCV64NodesGateEntry
import ImportedProofs.Discv5HandleMessage.RISCV64Service

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)
open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)
open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
open LookupAdvance (lookupArea)
open OnPong (Compatible privateByte)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage.RISCV64 (Service Certified)

def dispatchService (p : Placement) (base : Address) (l : Layout) (i : Input)
    (d : SendMessage.Input) (code : Address → Prop) (initial : Machine)
    (c : Driver p base l i d code initial) :
    Service (List Event) where
  entry := Boundary c
  run := Execution c
  steps := fun es => (es.map Event.steps).sum
  bound := ∀ es v, Execution c es v → es.length ≤ 5143 ∧ Budget c (es.map Event.steps).sum
  result := fun es v =>
      Result l i d code (ramView p initial) (ramView p v) ∧ Settlement c es v
  safe := fun es v =>
      Protected c es v
  isolated := fun es v =>
      RaceFree c es v
  effects := fun es v =>
      Settlement c es v

theorem dispatch_certified (p : Placement) (base : Address) (l : Layout) (i : Input)
    (d : SendMessage.Input) (code : Address → Prop) (initial : Machine)
    (c : Driver p base l i d code initial) :
    Certified p code initial (dispatchService p base l i d code initial c) := by
  have proof := HandleMessage.RISCV64.links.nodes
  constructor
  · exact proof.termination p base l i d code initial c
  intro ready es v path
  have abi := proof.abi p base l i d code initial c ready es v path
  have free := proof.concurrency p base l i d code initial c ready es v path
  exact ⟨proof.reference p base l i d code initial c ready es v path,
    proof.memorySafety.2 p base l i d code initial c ready es v path,
    free,proof.effects p base l i d code initial c ready es v path,
    ⟨abi.pc,abi.sp,abi.saved,abi.fixed⟩,free.text⟩

end Discv5.OnNodes.RISCV64
