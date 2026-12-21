import ImportedProofs.Secp256k1Sign.InitApplied
import ImportedProofs.Secp256k1Sign.RecordChangeEntryAccessRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeEndpointAccessRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeDispatchRISCV64

namespace Discv5.Init.RISCV64

open Discv5.RecordChange.RISCV64 (Incoming entry_update endpoint_update)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (window Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 32000
set_option maxHeartbeats 2600000

variable {s t : Machine} {p : Placement} {base : Address}

variable {m n : Arm64.Memory} {c : Config} {d : Fn} {xs : List EntrySet.Entry}

theorem incoming (h : PartialTable m (stateAddress s) c d xs)
    (keep : Same (window (view p s).byteAt (stateAddress s)) (stateAt m (stateAddress s))) :
    Incoming m ⟨c.seq,xs⟩ c.key p s := ⟨h.data,h.order.2,keep⟩

theorem entry_applied {item : EntrySet.Entry} {tr : List Access} (entry : Entry p s base)
    (run : Completed base s t tr)
    (apart : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬OwnsWrite p s (p.physical (stateAddress s + BitVec.ofNat 64 i)))
    (h : PartialTable m (stateAddress s) c d xs)
    (payload : input p s = item)
    (before : Same (window (view p s).byteAt (stateAddress s)) (stateAt m (stateAddress s)))
    (after : Same (window (view p t).byteAt (stateAddress s)) (stateAt n (stateAddress s))) :
    Applied m n (stateAddress s) xs [item] (t.regs.get? .x10) := by
  have ready := incoming h before
  have table : oldEntries p s = xs := ready.table
  have change := entry_update (seq := 0) entry run apart
  rw [table,payload] at change
  exact applied change before after

theorem endpoint_applied {tr : List SetEndpoint.RISCV64.Event} (entry : SetEndpoint.RISCV64.Entry p s base)
    (run : SetEndpoint.RISCV64.Completed p base s t tr)
    (apart : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬SetEndpoint.RISCV64.OwnsPhysical p s (p.physical (stateAddress s + BitVec.ofNat 64 i)))
    (h : PartialTable m (stateAddress s) c d xs)
    (payload : SetEndpoint.RISCV64.requestedEntries p s = c.writes)
    (before : Same (window (view p s).byteAt (stateAddress s)) (stateAt m (stateAddress s)))
    (after : Same (window (view p t).byteAt (stateAddress s)) (stateAt n (stateAddress s))) :
    Applied m n (stateAddress s) xs c.writes (t.regs.get? .x10) := by
  have ready := incoming h before
  have table : oldEntries p s = xs := ready.table
  have change := endpoint_update (seq := 0) entry run apart
  rw [table,payload] at change
  exact applied change before after

end Discv5.Init.RISCV64
