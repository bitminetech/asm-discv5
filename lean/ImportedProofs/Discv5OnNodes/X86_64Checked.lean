import ImportedProofs.Discv5OnNodes.X86_64Rights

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

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}



variable {e : NodesRecord.X86_64.Entry (visitLayout l i j x) s image}
    {history : NodesRecord.X86_64.History (visitLayout l i j x)}

structure Checked (code : Address → Prop) (d : SendMessage.Input) (c : NodesRecord.X86_64.Interface e)
    (history : NodesRecord.X86_64.History (visitLayout l i j x)) (t : Cpu) : Prop where
  result : NodesRecord.X86_64.Matches e history t
  returned : Returned s t
  post : VisitPost l i d code j x (NodesRecord.X86_64.expected e).action (byteView s.mem) (byteView t.mem)
  lookup : (NodesRecord.rowAt (visitLayout l i j x) (reader t)).map NodesRecord.lookupView =
    (NodesRecord.X86_64.expected e).lookup.map NodesRecord.lookupView
  effects : NodesRecord.X86_64.Accounted e t
  safe : NodesRecord.X86_64.Protected c history
  races : NodesRecord.X86_64.RaceFree e history
  frame : NodesRecord.X86_64.PeerFrame (visitLayout l i j x) s t
  steps : (history.wrapper s e.request).length + history.nested ≤
    NodesRecord.X86_64.stepLimit (ENRDecode.X86_64.instructionBudget)

theorem visit_exists (e : NodesRecord.X86_64.Entry (visitLayout l i j x) s image)
    (c : NodesRecord.X86_64.Interface e) : ∃ history t, NodesRecord.X86_64.Run e history t :=
  (X86_64.discv5_nodes_record.equal.termination _ s image e c).1

theorem visit_checked (g : Bounds l code) (space : Space l d (reserve l code))
    (core : Core (byteView s.mem) l d) (c : NodesRecord.X86_64.Interface e)
    (run : NodesRecord.X86_64.Run e history t) : Checked code d c history t := by
  have ret := X86_64.discv5_nodes_record.equal.abi _ s image e c history t run
  have concurrent := X86_64.discv5_nodes_record.equal.concurrency _ s image e c history t run
  exact ⟨X86_64.discv5_nodes_record.equal.reference _ s image e c history t run,
    record_return ret,visit_post g space core ret,ret.lookup,ret.effects,
    X86_64.discv5_nodes_record.equal.memorySafety.2 _ s image e c history t run,
    concurrent.1,concurrent.2,(X86_64.discv5_nodes_record.equal.termination _ s image e c).2 history t run⟩

end Discv5.OnNodes.X86_64
