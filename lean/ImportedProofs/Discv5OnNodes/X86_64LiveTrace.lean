import ImportedProofs.Discv5OnNodes.X86_64Big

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

open NodesRecord (Descriptor total)

variable {e : NodesRecord.X86_64.Entry (visitLayout l i j x) s image}
  {f : NodesRecord.X86_64.Entry (visitLayout l i j x) t image}
  {ha hb : NodesRecord.X86_64.History (visitLayout l i j x)}
  {u w : Cpu}


structure DecoderData (e : NodesRecord.X86_64.Entry (visitLayout l i j x) s image) (f : NodesRecord.X86_64.Entry (visitLayout l i j x) t image) : Prop where
  regs : s.regs = t.regs
  request : sought (reader s) (byteView s.mem) l i = sought (reader t) (byteView t.mem) l i
  table : OnAddNode.X86_64.PublicTable ((reader s).table l.scratch.base) ((reader t).table l.scratch.base)
  rows : ∀ k, selected i = some k → NodesRecord.RowPublic (visitLayout l i j x) (reader s) (reader t)
  used : NodesRecord.usedAt (visitLayout l i j x) (reader s) = NodesRecord.usedAt (visitLayout l i j x) (reader t)
  authorities : ∀ d (ka : e.item = some d) (kb : f.item = some d) (small : d.wire.size ≤ 300),
    let a := ((e.list d ka).load small).e.decoder
    let b := ((f.list d kb).load small).e.decoder
    a.caller = b.caller ∧ a.point = b.point ∧ a.verify = b.verify

theorem record_trace (pc : s.rip = t.rip) (ca : NodesRecord.X86_64.Interface e) (cb : NodesRecord.X86_64.Interface f)
    (offset : ∀ d, e.item = some d → d.wire.size ≤ 300 →
      (byteView s.mem).read64 ((visitLayout l i j x).item.base+8#64) = (byteView t.mem).read64 ((visitLayout l i j x).item.base+8#64))
    (load : ∀ d, e.item = some d → d.wire.size ≤ 300 → DecoderData e f)
    (left : NodesRecord.X86_64.Run e ha u) (right : NodesRecord.X86_64.Run f hb w) :
    RecordTrace e f ha hb := by
  rcases descriptors e f offset with eq | ⟨d,b,first,second,big,len⟩
  · cases first : e.item with
    | none => exact bytes_trace pc first (eq.symm.trans first) left right
    | some d =>
      by_cases big : 300 < (total d.length).toNat
      · exact large_trace pc first (eq.symm.trans first) big rfl left right
      have small : d.wire.size ≤ 300 := by
        rw [NodesRecord.Descriptor.wire,← d.size e.valid]
        exact Nat.le_of_not_gt big
      have data := load d first small
      have request := (request_at e).trans (data.request.trans (request_at f).symm)
      have same : NodesRecord.X86_64.SameInput e f :=
        ⟨data.regs,pc,eq,request,data.table,data.rows,data.used,data.authorities⟩
      obtain ⟨nested,wrap⟩ := (links.recordCall.publicTrace _ _ _ _ e f ca cb same).1 ha hb u w left right
      exact ⟨wrap,.inl nested,links.recordCall.disclosure _ _ _ _ e f ca cb same ha hb u w left right,
        .inl (links.recordCall.publicTrace _ _ _ _ e f ca cb same).2⟩
  · exact large_trace pc first second big len left right

end Discv5.OnNodes.X86_64
