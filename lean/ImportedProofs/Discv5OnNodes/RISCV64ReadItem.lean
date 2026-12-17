import ImportedProofs.Discv5OnNodes.Canonical
import ImportedProofs.Discv5OnNodes.RISCV64Evidence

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

theorem request_at (entry : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image) :
    entry.request = sought (reader p s) (ramView p s) l i :=
  request_unique entry.init (record_views p s)

/-- An oversized list is discarded before its payload address is read. -/
theorem descriptors (e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image) (f : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base t image)
    (publicOffset : ∀ d, e.item = some d → d.wire.size ≤ 300 →
      (ramView p s).read64 ((visitLayout l i j x).item.base+8#64) = (ramView p t).read64 ((visitLayout l i j x).item.base+8#64)) :
    e.item = f.item ∨
    ∃ d b, e.item = some d ∧ f.item = some b ∧
      300 < (total d.length).toNat ∧ d.length = b.length := by
  cases left : e.item with
  | none =>
    obtain ⟨raw,bytes⟩ := e.bytes left
    cases right : f.item with
    | none => exact .inl rfl
    | some b => exact False.elim (by have bad := bytes.symm.trans b.descriptor; cases bad)
  | some d =>
    cases right : f.item with
    | none =>
      obtain ⟨raw,bytes⟩ := f.bytes right
      have bad := bytes.symm.trans d.descriptor
      cases bad
    | some b =>
      have len := length_unique d b
      by_cases big : 300 < (total d.length).toNat
      · exact .inr ⟨d,b,rfl,rfl,big,len⟩
      have small : d.wire.size ≤ 300 := by
        rw [NodesRecord.Descriptor.wire,← d.size e.valid]
        exact Nat.le_of_not_gt big
      have other : b.wire.size ≤ 300 := by
        rw [NodesRecord.Descriptor.wire,← b.size f.valid,← len]
        exact Nat.le_of_not_gt big
      have first := ((e.list d left).load small).e.offset
      have second := ((f.list b right).load other).e.offset
      have eq := publicOffset d left small
      rw [view_word,view_word] at eq
      exact .inl (congrArg some (descriptor_unique e.valid d b
        (first.symm.trans (eq.trans second))))

theorem over_limit {d : Descriptor (visitLayout l i j x)} (hit : e.item = some d)
    (big : 300 < (total d.length).toNat) (run : NodesRecord.RISCV64.Run e ha u) :
    ha = .large d := by
  have size : 300 < d.wire.size := by
    rw [NodesRecord.Descriptor.wire,← d.size e.valid]
    exact big
  cases run with
  | bytes miss => rw [hit] at miss; contradiction
  | large eq => rw [hit] at eq; cases eq; rfl
  | rejected eq small | checked eq small =>
    rw [hit] at eq
    cases eq
    exact False.elim (Nat.not_le.mpr size small)

end Discv5.OnNodes.RISCV64
