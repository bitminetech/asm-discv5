import ImportedProofs.Discv5OnNodes.ARM64Big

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

open NodesRecord (Descriptor total)

variable {e : NodesRecord.ARM64.Entry (visitLayout l i j x) s image}
  {f : NodesRecord.ARM64.Entry (visitLayout l i j x) t image}
  {ha hb : NodesRecord.ARM64.History (visitLayout l i j x)}
  {u w : State}

open Discv5.ENRDecode.ARM64.Architectural (registers)

structure DecoderData (e : NodesRecord.ARM64.Entry (visitLayout l i j x) s image) (f : NodesRecord.ARM64.Entry (visitLayout l i j x) t image) : Prop where
  regs : registers s = registers t
  visible : ∀ q, (NodesRecord.ARM64.deployment (visitLayout l i j x) s image).immutable q →
    ¬(visitLayout l i j x).stack.Contains q ∧ s.mem.read8 q = t.mem.read8 q
  request : sought (reader s) s.mem l i = sought (reader t) t.mem l i
  table : OnAddNode.ARM64.PublicTable ((reader s).table l.scratch.base) ((reader t).table l.scratch.base)
  rows : ∀ k, selected i = some k → NodesRecord.RowPublic (visitLayout l i j x) (reader s) (reader t)
  used : NodesRecord.usedAt (visitLayout l i j x) (reader s) = NodesRecord.usedAt (visitLayout l i j x) (reader t)

theorem record_trace (pc : s.pc = t.pc) (ca : NodesRecord.ARM64.Interface e) (cb : NodesRecord.ARM64.Interface f)
    (offset : ∀ d, e.item = some d → d.wire.size ≤ 300 →
      s.mem.read64 ((visitLayout l i j x).item.base+8#64) = t.mem.read64 ((visitLayout l i j x).item.base+8#64))
    (load : ∀ d, e.item = some d → d.wire.size ≤ 300 → DecoderData e f)
    (left : NodesRecord.ARM64.Run e ha u) (right : NodesRecord.ARM64.Run f hb w) :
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
      have same : NodesRecord.ARM64.SameInput e f :=
        ⟨data.regs,pc,data.visible,eq,request,data.table,data.rows,data.used⟩
      obtain ⟨nested,wrap⟩ := (links.recordCall.publicTrace _ _ _ _ e f ca cb same).1 ha hb u w left right
      exact ⟨wrap,.inl nested,links.recordCall.disclosure _ _ _ _ e f ca cb same ha hb u w left right,
        .inl (links.recordCall.publicTrace _ _ _ _ e f ca cb same).2⟩
  · exact large_trace pc first second big len left right

end Discv5.OnNodes.ARM64
