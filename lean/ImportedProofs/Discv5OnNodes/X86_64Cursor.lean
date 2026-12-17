import ImportedProofs.Discv5OnNodes.Loop
import ImportedProofs.Discv5OnNodes.X86_64Checked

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

variable {k : Nat} {u : Cpu} {original : SendMessage.Input}

structure ScanRegs (l : Layout) (i : Input) (k : Nat) (s : Cpu) : Prop where
  request : s.regs.rbx = (record l (indexOf i)).base
  index : s.regs.rbp = (num k)
  limit : s.regs.r12 = (num (stop i.query))
  origin : s.regs.r13 = (OnPong.origin l i.query)
  lookup : s.regs.r14 = (lookupAddr l i)
  count : (byteView s.mem).read64 (top l) = (reported i)

structure Visiting (l : Layout) (i : Input) (j k : Nat) (s : Cpu) : Prop extends ScanRegs l i k s where
  item : s.regs.rsi = (OnPong.location l i.query j)

theorem visit_args (row : Visiting l i j k s) (pin : Pinned l code initial (sitePC initial.rip 61) s) :
    RecordArgs l i j (nodes_recordCall initial.rip s) := by
  exact ⟨pin.work,row.item,row.request,row.lookup⟩

theorem visit_cursor (o : Start l i original code initial) (row : Visiting l i j k s)
    (pin : Pinned l code initial (sitePC initial.rip 61) s) :
    ScanRegs l i k (nodes_recordCall initial.rip s) := by
  have call := visit_handoff o pin
  have same : SameBytes (byteView s.mem) (byteView (nodes_recordCall initial.rip s).mem) (own l) :=
    ⟨o.envelope.valid,fun q hit => call.setup q (.inl (.inr hit))⟩
  refine ⟨row.request,row.index,row.limit,row.origin,row.lookup,?_⟩
  exact (same.first (by rw [o.parent];change 8 ≤ 80;decide)).trans row.count

end Discv5.OnNodes.X86_64
