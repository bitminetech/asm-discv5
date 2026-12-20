import ImportedProofs.Secp256k1Sign.RecordChangeSetter
import Equal.Discv5EntrySetRISCV64
import Equal.Discv5SetEndpointRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change (Setter)
open Discv5.EntrySet.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM (mappedBytes)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

variable {s t : Machine} {p : Placement} {base : Address} {seq : UInt64}

theorem entry_completed {tr : List Access} (entry : Entry p s base)
    (run : Completed base s t tr) :
    Setter ⟨seq,oldEntries p s⟩ [input p s] (slotByte p s s) (slotByte p s t)
      (t.regs.get? .x10) (mappedBytes (view p t) (countAddress s) 8) := by
  have h := _root_.RISCV64.discv5_entry_set.equal.reference.1 p s base t tr entry run
  have len : (oldEntries p s).length = count p s := by
    simp [oldEntries,entries]
  exact Setter.single returnCode (by intro e; cases e <;> rfl) len
    h.1 h.2.1 h.2.2.2

theorem endpoint_completed {tr : List SetEndpoint.RISCV64.Event}
    (entry : SetEndpoint.RISCV64.Entry p s base)
    (run : SetEndpoint.RISCV64.Completed p base s t tr) :
    Setter ⟨seq,oldEntries p s⟩ (SetEndpoint.RISCV64.requestedEntries p s)
      (slotByte p s s) (slotByte p s t) (t.regs.get? .x10)
      (mappedBytes (view p t) (countAddress s) 8) := by
  obtain ⟨h,bytes⟩ := _root_.RISCV64.discv5_set_endpoint.equal.reference p s base t tr entry run
  exact ⟨h.1,h.2.1,bytes⟩

end Discv5.RecordChange.RISCV64
