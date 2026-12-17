import ImportedProofs.Discv5OnNodes.RISCV64Rights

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

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}



variable {e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image}
    {history : NodesRecord.RISCV64.History (visitLayout l i j x)}

structure Checked (code : Address → Prop) (d : SendMessage.Input) (c : NodesRecord.RISCV64.Interface e)
    (history : NodesRecord.RISCV64.History (visitLayout l i j x)) (t : Machine) : Prop where
  result : NodesRecord.RISCV64.Matches e history t
  returned : Returned s t
  post : VisitPost l i d code j x (NodesRecord.RISCV64.expected e).action (ramView p s) (ramView p t)
  lookup : (NodesRecord.rowAt (visitLayout l i j x) (reader p t)).map NodesRecord.lookupView =
    (NodesRecord.RISCV64.expected e).lookup.map NodesRecord.lookupView
  effects : NodesRecord.RISCV64.Accounted e t
  safe : NodesRecord.RISCV64.Protected c history
  races : NodesRecord.RISCV64.RaceFree e history
  frame : NodesRecord.RISCV64.PeerFrame (visitLayout l i j x) p s t
  steps : (history.wrapper s base e.request).length + history.nested ≤
    NodesRecord.RISCV64.stepLimit (ENRDecode.RISCV64.decoderBound image)

theorem visit_exists (e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image)
    (c : NodesRecord.RISCV64.Interface e) : ∃ history t, NodesRecord.RISCV64.Run e history t :=
  (RISCV64.discv5_nodes_record.equal.termination _ p base s image e c).1

theorem visit_checked (g : Bounds l code) (space : Space l d (reserve l code))
    (linear : RequestDispatch.RISCV64.Linear p l (reserve l code))
    (core : Core (ramView p s) l d) (c : NodesRecord.RISCV64.Interface e)
    (run : NodesRecord.RISCV64.Run e history t) : Checked code d c history t := by
  have ret := RISCV64.discv5_nodes_record.equal.abi _ p base s image e c history t run
  have concurrent := RISCV64.discv5_nodes_record.equal.concurrency _ p base s image e c history t run
  exact ⟨RISCV64.discv5_nodes_record.equal.reference _ p base s image e c history t run,
    record_return ret,visit_post g space linear core ret,ret.lookup,ret.effects,
    RISCV64.discv5_nodes_record.equal.memorySafety.2 _ p base s image e c history t run,
    concurrent.1,concurrent.2,(RISCV64.discv5_nodes_record.equal.termination _ p base s image e c).2 history t run⟩

end Discv5.OnNodes.RISCV64
