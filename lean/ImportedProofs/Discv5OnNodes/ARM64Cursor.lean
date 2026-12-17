import ImportedProofs.Discv5OnNodes.Loop
import ImportedProofs.Discv5OnNodes.ARM64Checked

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

variable {k : Nat} {u : State} {original : SendMessage.Input}

structure ScanRegs (l : Layout) (i : Input) (k : Nat) (s : State) : Prop where
  request : s.readReg64 (.gpr 19) = (record l (indexOf i)).base
  index : s.readReg64 (.gpr 20) = (num k)
  limit : s.readReg64 (.gpr 21) = (num (stop i.query))
  origin : s.readReg64 (.gpr 22) = (OnPong.origin l i.query)
  lookup : s.readReg64 (.gpr 23) = (lookupAddr l i)
  count : s.readReg64 (.gpr 25) = (reported i)

structure Visiting (l : Layout) (i : Input) (j k : Nat) (s : State) : Prop extends ScanRegs l i k s where
  item : s.readReg64 (.gpr 24) = (OnPong.location l i.query j)
  flags : s.pstate = Discv5.Model.Closer.ARM64.compareFlags (num j) (num (stop i.query))

theorem visit_args (row : Visiting l i j k s) (pin : Pinned l code initial (sitePC initial.pc 67) s) :
    RecordArgs l i j (nodes_recordCall initial.pc s) := by
  exact ⟨pin.work,row.item,row.request,row.lookup⟩

theorem visit_cursor (row : Visiting l i j k s)
    (_pin : Pinned l code initial (sitePC initial.pc 67) s) :
    ScanRegs l i k (nodes_recordCall initial.pc s) := by
  exact ⟨row.request,row.index,row.limit,row.origin,row.lookup,row.count⟩

end Discv5.OnNodes.ARM64
