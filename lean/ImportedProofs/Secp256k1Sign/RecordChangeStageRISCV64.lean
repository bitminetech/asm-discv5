import ImportedProofs.Secp256k1Sign.RecordChangeStaging
import ImportedProofs.Secp256k1Sign.RecordChangeUpdateRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Staged slots window read_count off_table)
open Discv5.EntrySet.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM (mappedBytes)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {s t : Machine} {p : Placement} {base : Address} {seq : UInt64}

theorem slot_view (p : Placement) (s t : Machine) :
    slotByte p s t = slots (window (view p t).byteAt (stateAddress s)) := by
  funext i j
  simp only [slotByte,slotAddress,tableAddress,EntrySet.entriesOffset,EntrySet.slotSize,
    slots,window,BitVec.ofNat_add,← BitVec.add_assoc,Nat.mul_comm 96 i]

theorem count_view (p : Placement) (s t : Machine) (j : Nat) (hj : j < 8) :
    window (view p t).byteAt (stateAddress s) (496+j) = Action.littleByte (mappedBytes (view p t) (countAddress s) 8) j := by
  unfold window countAddress EntrySet.countOffset
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  generalize stateAddress s + BitVec.ofNat 64 496 = a
  simp only [mappedBytes,BitVec.add_assoc,BitVec.reduceAdd]
  generalize b1 : (view p t).byteAt (a + 1#64) = v1
  generalize b2 : (view p t).byteAt (a + 2#64) = v2
  generalize b3 : (view p t).byteAt (a + 3#64) = v3
  generalize b4 : (view p t).byteAt (a + 4#64) = v4
  generalize b5 : (view p t).byteAt (a + 5#64) = v5
  generalize b6 : (view p t).byteAt (a + 6#64) = v6
  generalize b7 : (view p t).byteAt (a + 7#64) = v7
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Action.littleByte] <;> bv_decide

theorem entry_staged {tr : List Access} (entry : Entry p s base)
    (run : Completed base s t tr)
    (apart : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬OwnsWrite p s (p.physical (stateAddress s + BitVec.ofNat 64 i))) :
    Staged ⟨seq,oldEntries p s⟩ [input p s]
      (window (view p s).byteAt (stateAddress s)) (window (view p t).byteAt (stateAddress s))
      (t.regs.get? .x10) := by
  have update := entry_completed (seq := seq) entry run
  rw [slot_view,slot_view] at update
  refine ⟨_,update,count_view p s t,?_⟩
  intro i hi off
  have frame := (_root_.RISCV64.discv5_entry_set.equal.memorySafety p s base t tr entry run).2.2
  exact congrArg (fun b => b.getD 0) (frame _ (apart i hi off))

theorem endpoint_staged {tr : List SetEndpoint.RISCV64.Event} (entry : SetEndpoint.RISCV64.Entry p s base)
    (run : SetEndpoint.RISCV64.Completed p base s t tr)
    (apart : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬SetEndpoint.RISCV64.OwnsPhysical p s (p.physical (stateAddress s + BitVec.ofNat 64 i))) :
    Staged ⟨seq,oldEntries p s⟩ (SetEndpoint.RISCV64.requestedEntries p s)
      (window (view p s).byteAt (stateAddress s)) (window (view p t).byteAt (stateAddress s))
      (t.regs.get? .x10) := by
  have update := endpoint_completed (seq := seq) entry run
  rw [slot_view,slot_view] at update
  refine ⟨_,update,count_view p s t,?_⟩
  intro i hi off
  have frame := (SetEndpoint.RISCV64.completed_reference entry run).2.1.outside
  exact congrArg (fun b => b.getD 0) (frame _ (apart i hi off))

end Discv5.RecordChange.RISCV64
