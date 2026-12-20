import ImportedProofs.Secp256k1Sign.RecordChangeHandoff
import ImportedProofs.Secp256k1Sign.RecordChangeStageRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild (location slot)
open Discv5.RecordBuild.Change (field row Rows rows rows_enr Update)
open Discv5.EntrySet.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {s t : Machine} {p : Placement} {base : Address}

theorem read_row (p : Placement) (s t : Machine) (i : Nat) :
    readSlot p s t i = row (view p t).byteAt (location (stateAddress s) i) := by
  have addr : slotAddress s i = location (stateAddress s) i := by
    simp only [slotAddress,tableAddress,location,slot,BitVec.ofNat_add,← BitVec.add_assoc]
  simp [readSlot,slotByte,addr,row,EntrySet.keyOffset,EntrySet.valueOffset]
  exact ⟨rfl,rfl⟩

theorem entry_rows {tr : List Access} (entry : Entry p s base)
    (run : Completed base s t tr) :
    Rows (view p t).byteAt (stateAddress s) (EntrySet.update (oldEntries p s) (input p s)).2 := by
  have h := _root_.RISCV64.discv5_entry_set.equal.reference.1 p s base t tr entry run
  exact rows_enr (read_row p s t) h.2.2.1

theorem endpoint_rows {tr : List SetEndpoint.RISCV64.Event} (entry : SetEndpoint.RISCV64.Entry p s base)
    (run : SetEndpoint.RISCV64.Completed p base s t tr) :
    Rows (view p t).byteAt (stateAddress s) (SetEndpoint.update (oldEntries p s) (SetEndpoint.RISCV64.requestedEntries p s)).2 := by
  have h := _root_.RISCV64.discv5_set_endpoint.equal.reference p s base t tr entry run
  exact rows (read_row p s t) h.1.2.2

variable {seq : UInt64}

theorem entry_update {tr : List Access} (entry : Entry p s base)
    (run : Completed base s t tr)
    (apart : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬OwnsWrite p s (p.physical (stateAddress s + BitVec.ofNat 64 i))) :
    Update ⟨seq,oldEntries p s⟩ [input p s]
      (view p s).byteAt (view p t).byteAt (stateAddress s)
      (t.regs.get? .x10) := by
  refine ⟨entry_staged entry run apart,?_⟩
  simp only [RecordBuild.Change.next,RecordBuild.Change.singleton]
  exact entry_rows entry run

theorem endpoint_update {tr : List SetEndpoint.RISCV64.Event} (entry : SetEndpoint.RISCV64.Entry p s base)
    (run : SetEndpoint.RISCV64.Completed p base s t tr)
    (apart : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬SetEndpoint.RISCV64.OwnsPhysical p s (p.physical (stateAddress s + BitVec.ofNat 64 i))) :
    Update ⟨seq,oldEntries p s⟩ (SetEndpoint.RISCV64.requestedEntries p s)
      (view p s).byteAt (view p t).byteAt (stateAddress s)
      (t.regs.get? .x10) := by
  refine ⟨endpoint_staged entry run apart,?_⟩
  exact endpoint_rows entry run

end Discv5.RecordChange.RISCV64
