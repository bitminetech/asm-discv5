import ImportedProofs.Discv5OnNodes.ARM64Account
import ImportedProofs.Discv5OnNodes.Footprint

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

theorem visit_post (g : Bounds l code) (v : Space l d (reserve l code))
    (core : Core s.mem l d) (post : NodesRecord.ARM64.Returned e t) :
    VisitPost l i d code j x (NodesRecord.ARM64.expected e).action s.mem t.mem := by
  refine ⟨?_,?_,visit_queue v.valid core post.effects,
    (record_views t).bounded (i := i) (j := j) (x := x) post.bounded⟩
  · intro a safe
    exact Crypto.ARM64.Imported.read8_of_cell a (post.frame a safe.1 safe.2.1)
  · intro a hit
    obtain ⟨outside,free⟩ := borrow_away g v e.valid hit
    exact Crypto.ARM64.Imported.read8_of_cell a (post.frame a outside free)

end Discv5.OnNodes.ARM64
