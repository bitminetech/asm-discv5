import ImportedProofs.Discv5OnNodes.ARM64Select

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

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

def InputRows (l : Layout) (i : Input) (initial : State) :=
  Selected i → Sources l i initial.mem ∧ UsableLookup (activeRow (reader initial) l i)

theorem begin_scan (o : Start l i d code initial) (sel : Selected i)
    (rows : InputRows l i initial) (clean : Unchanged l initial.mem s.mem) :
    Scanned l i d code initial.mem (reader s) s.mem (OnNodes.start i.query) := by
  have data := o.before
  obtain ⟨src,good⟩ := rows sel
  have initialLoop : Loop l i d code (reader initial) initial.mem :=
    ⟨sel,sel.geometry o.envelope o.retire data,o.retire,data.data,data.routing,
      src,record_views initial,good,data.clock⟩
  have loop := initialLoop.keep (record_views s) clean
  have endAt := queue_at data.valid data.data
  exact ⟨d.used,loop,endAt.same ⟨data.valid.actions.1,fun q hit => clean q (.inr (.inr hit))⟩,
    Trail.begin data.valid sel data (record_views s) clean⟩

end Discv5.OnNodes.ARM64
