import ImportedProofs.Discv5OnNodes.ARM64Rights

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

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}



variable {e : NodesRecord.ARM64.Entry (visitLayout l i j x) s image}
    {history : NodesRecord.ARM64.History (visitLayout l i j x)}

structure Checked (code : Address → Prop) (d : SendMessage.Input) (c : NodesRecord.ARM64.Interface e)
    (history : NodesRecord.ARM64.History (visitLayout l i j x)) (t : State) : Prop where
  result : NodesRecord.ARM64.Matches e history t
  returned : Returned s t
  post : VisitPost l i d code j x (NodesRecord.ARM64.expected e).action s.mem t.mem
  lookup : (NodesRecord.rowAt (visitLayout l i j x) (reader t)).map NodesRecord.lookupView =
    (NodesRecord.ARM64.expected e).lookup.map NodesRecord.lookupView
  effects : NodesRecord.ARM64.Accounted e t
  safe : NodesRecord.ARM64.Protected c history
  races : NodesRecord.ARM64.RaceFree e history
  frame : NodesRecord.ARM64.PeerFrame (visitLayout l i j x) s t
  steps : (history.wrapper s e.request).length + history.nested ≤
    NodesRecord.ARM64.stepLimit (ENRDecode.ARM64.instructionCeiling)

theorem visit_exists (e : NodesRecord.ARM64.Entry (visitLayout l i j x) s image)
    (c : NodesRecord.ARM64.Interface e) : ∃ history t, NodesRecord.ARM64.Run e history t :=
  (ARM64.discv5_nodes_record.equal.termination _ s image e c).1

theorem visit_checked (g : Bounds l code) (space : Space l d (reserve l code))
    (core : Core s.mem l d) (c : NodesRecord.ARM64.Interface e)
    (run : NodesRecord.ARM64.Run e history t) : Checked code d c history t := by
  have ret := ARM64.discv5_nodes_record.equal.abi _ s image e c history t run
  have concurrent := ARM64.discv5_nodes_record.equal.concurrency _ s image e c history t run
  exact ⟨ARM64.discv5_nodes_record.equal.reference _ s image e c history t run,
    record_return ret,visit_post g space core ret,ret.lookup,ret.effects,
    ARM64.discv5_nodes_record.equal.memorySafety.2 _ s image e c history t run,
    concurrent.1,concurrent.2,(ARM64.discv5_nodes_record.equal.termination _ s image e c).2 history t run⟩

end Discv5.OnNodes.ARM64
