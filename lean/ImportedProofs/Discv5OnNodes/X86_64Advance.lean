import ImportedProofs.Discv5OnNodes.X86_64Inspect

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

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

open Reference.MsgField (subtreeRecords)

theorem advance_rule (o : Start l i d code initial)
    (hit : OnNodes.Child i.query j x)
    (w : Inv l i d code initial (.advance j x) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.advance j)) s (Inv l i d code initial (.visit j x)) := by
  obtain ⟨h,scan,row⟩ := w
  have span : (byteView s.mem).read64 ((OnPong.location l i.query j)+24#64) = (num (subtreeRecords x)) :=
    scan.choose_spec.1.sources.spans j x hit
  obtain ⟨pathA,curA⟩ := getChild_run o.entry (h.cursor o guard)
  have start : Travel s (getChildState initial.rip s) :=
    travel_getChild initial.rip s
  have addr : (getChildState initial.rip s).regs.rsi = (OnPong.location l i.query j) := by
    change (s.regs.rbp <<< 5) + s.regs.r13 = _
    rw [row.index,row.origin,location_eq,BitVec.add_comm]
  have raw : s.mem.readSize .q ((OnPong.location l i.query j)+24#64) = (num (subtreeRecords x)) := by rw [byteView_read64]; exact span
  obtain ⟨pathB,curB⟩ := childSpan_run o.entry curA (congrArg (· + 24#64) addr) raw
  have step := start.trans (travel_childSpan initial.rip (num (subtreeRecords x)) (getChildState initial.rip s))
  have pins := step.pins h curB.pc
  apply local_step (pathA.append pathB) (by intro e; cases e)
  refine ⟨pins,scan,⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩⟩
  · exact row.request
  · change s.regs.rbp + (num (subtreeRecords x)) = _; rw [row.index,num_add]
  · exact row.limit
  · exact row.origin
  · exact row.lookup
  · exact row.count
  · exact addr

end Discv5.OnNodes.X86_64
