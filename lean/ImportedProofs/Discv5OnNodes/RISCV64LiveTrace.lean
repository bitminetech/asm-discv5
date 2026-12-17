import ImportedProofs.Discv5OnNodes.RISCV64Big

noncomputable section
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

open NodesRecord (Descriptor total)

variable {e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image}
  {f : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base t image}
  {ha hb : NodesRecord.RISCV64.History (visitLayout l i j x)}
  {u w : Machine}


structure DecoderData (e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image) (f : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base t image) : Prop where
  regs : ∀ i, Crypto.RISCV64.SailPort.readGpr s i = Crypto.RISCV64.SailPort.readGpr t i
  request : sought (reader p s) (ramView p s) l i = sought (reader p t) (ramView p t) l i
  table : OnAddNode.RISCV64.PublicTable ((reader p s).table l.scratch.base) ((reader p t).table l.scratch.base)
  rows : ∀ k, selected i = some k → NodesRecord.RowPublic (visitLayout l i j x) (reader p s) (reader p t)
  used : NodesRecord.usedAt (visitLayout l i j x) (reader p s) = NodesRecord.usedAt (visitLayout l i j x) (reader p t)

theorem record_trace (ca : NodesRecord.RISCV64.Interface e) (cb : NodesRecord.RISCV64.Interface f)
    (offset : ∀ d, e.item = some d → d.wire.size ≤ 300 →
      (ramView p s).read64 ((visitLayout l i j x).item.base+8#64) = (ramView p t).read64 ((visitLayout l i j x).item.base+8#64))
    (load : ∀ d, e.item = some d → d.wire.size ≤ 300 → DecoderData e f)
    (left : NodesRecord.RISCV64.Run e ha u) (right : NodesRecord.RISCV64.Run f hb w) :
    RecordTrace e f ha hb := by
  rcases descriptors e f offset with eq | ⟨d,b,first,second,big,len⟩
  · cases first : e.item with
    | none => exact bytes_trace first (eq.symm.trans first) left right
    | some d =>
      by_cases big : 300 < (total d.length).toNat
      · exact large_trace first (eq.symm.trans first) big rfl left right
      have small : d.wire.size ≤ 300 := by
        rw [NodesRecord.Descriptor.wire,← d.size e.valid]
        exact Nat.le_of_not_gt big
      have data := load d first small
      have request := (request_at e).trans (data.request.trans (request_at f).symm)
      have same : NodesRecord.RISCV64.SameInput e f :=
        ⟨data.regs,eq,request,data.table,data.rows,data.used⟩
      obtain ⟨nested,wrap⟩ := (links.recordCall.publicTrace _ _ _ _ _ _ e f ca cb same).1 ha hb u w left right
      exact ⟨wrap,.inl nested,links.recordCall.disclosure _ _ _ _ _ _ e f ca cb same ha hb u w left right,
        .inl (links.recordCall.publicTrace _ _ _ _ _ _ e f ca cb same).2⟩
  · exact large_trace first second big len left right

end Discv5.OnNodes.RISCV64
