import ImportedProofs.Secp256k1Sign.RecordChangeOriginal
import ImportedProofs.Secp256k1Sign.RecordChangeLayoutRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild (location slot)
open Discv5.RecordBuild.Change (field row Rows rows rows_enr Update)
open Discv5.EntrySet.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild (Input StateInput stateAt)
open Discv5.RecordBuild.Change

variable {s t : Machine} {p : Placement} {base : Address}
variable {x : Input} {req : Request} {sk : Vector UInt8 32} {m : Arm64.Memory} {saved : StateBytes}

structure Incoming (m : Arm64.Memory) (x : Input) (sk : Vector UInt8 32) (p : Placement) (s : Machine) : Prop where
  data : StateInput m (stateAddress s) x sk
  order : x.entries.Pairwise SetEndpoint.KeyBefore
  stable : Same (window (view p s).byteAt (stateAddress s)) (stateAt m (stateAddress s))

theorem Incoming.count_eq (h : Incoming m x sk p s) : count p s = x.entries.length :=
  original_count h.data h.stable _ (count_view p s s)

theorem Incoming.table (h : Incoming m x sk p s) : oldEntries p s = x.entries := by
  rw [oldEntries,h.count_eq]
  exact original_table h.data h.stable _ (read_row p s s)

theorem Incoming.valid (h : Incoming m x sk p s) :
    count p s ≤ EntrySet.capacity ∧ (∀ e ∈ oldEntries p s, e.Valid) ∧
      (oldEntries p s).Pairwise SetEndpoint.KeyBefore := by
  rw [h.count_eq,h.table]
  exact ⟨h.data.valid.1,h.data.valid.2,h.order⟩

theorem entry_decision {tr : List Access} (entry : Entry p s base)
    (run : Completed base s t tr)
    (apart : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬OwnsWrite p s (p.physical (stateAddress s + BitVec.ofNat 64 i)))
    (h : Incoming m x sk p s) (valid : req.Valid)
    (snapshot : Snapshot (stateAt m (stateAddress s)) saved)
    (writes : [input p s] = req.writes) :
    ∃ rc, t.regs.get? .x10 = some rc ∧
      Decision x req sk (stateAt m (stateAddress s)) saved
      (view p s).byteAt (view p t).byteAt (stateAddress s) rc := by
  have effect := entry_update (seq := x.seq) entry run apart
  rw [h.table,writes] at effect
  obtain ⟨_,setter,_⟩ := effect.effect
  refine ⟨_,setter.code,?_⟩
  rw [setter.code] at effect
  exact original_decision h.data h.order valid snapshot h.stable effect

theorem endpoint_decision {tr : List SetEndpoint.RISCV64.Event} (entry : SetEndpoint.RISCV64.Entry p s base)
    (run : SetEndpoint.RISCV64.Completed p base s t tr)
    (apart : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬SetEndpoint.RISCV64.OwnsPhysical p s (p.physical (stateAddress s + BitVec.ofNat 64 i)))
    (h : Incoming m x sk p s) (valid : req.Valid)
    (snapshot : Snapshot (stateAt m (stateAddress s)) saved)
    (writes : SetEndpoint.RISCV64.requestedEntries p s = req.writes) :
    ∃ rc, t.regs.get? .x10 = some rc ∧
      Decision x req sk (stateAt m (stateAddress s)) saved
      (view p s).byteAt (view p t).byteAt (stateAddress s) rc := by
  have effect := endpoint_update (seq := x.seq) entry run apart
  rw [h.table,writes] at effect
  obtain ⟨_,setter,_⟩ := effect.effect
  refine ⟨_,setter.code,?_⟩
  rw [setter.code] at effect
  exact original_decision h.data h.order valid snapshot h.stable effect

end Discv5.RecordChange.RISCV64
