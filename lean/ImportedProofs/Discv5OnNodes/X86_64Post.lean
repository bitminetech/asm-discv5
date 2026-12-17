import ImportedProofs.Discv5OnNodes.X86_64Account
import ImportedProofs.Discv5OnNodes.Footprint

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

theorem visit_post (g : Bounds l code) (v : Space l d (reserve l code))
    (core : Core (byteView s.mem) l d) (post : NodesRecord.X86_64.Returned e t) :
    VisitPost l i d code j x (NodesRecord.X86_64.expected e).action (byteView s.mem) (byteView t.mem) := by
  refine ⟨?_,?_,visit_queue v.valid core post.effects,
    (record_views t).bounded (i := i) (j := j) (x := x) post.bounded⟩
  · intro a safe
    exact post.frame a safe.1 safe.2.1
  · intro a hit
    obtain ⟨outside,free⟩ := borrow_away g v e.valid hit
    exact post.frame a outside free

end Discv5.OnNodes.X86_64
