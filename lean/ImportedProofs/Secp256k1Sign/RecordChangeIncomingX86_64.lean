import ImportedProofs.Secp256k1Sign.RecordChangeOriginal
import ImportedProofs.Secp256k1Sign.RecordChangeLayoutX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.Baseline (Address)
open Discv5.RecordBuild (location slot)
open Discv5.RecordBuild.Change (field row Rows rows rows_enr Update)
open Discv5.EntrySet.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild (Input StateInput stateAt)
open Discv5.RecordBuild.Change

variable {s t : Cpu} {g : Grants}
variable {x : Input} {req : Request} {sk : Vector UInt8 32} {m : Arm64.Memory} {saved : StateBytes}

structure Incoming (m : Arm64.Memory) (x : Input) (sk : Vector UInt8 32) (s : Cpu) : Prop where
  data : StateInput m (stateAddress s) x sk
  order : x.entries.Pairwise SetEndpoint.KeyBefore
  stable : Same (window s.mem.read (stateAddress s)) (stateAt m (stateAddress s))

theorem Incoming.count_eq (h : Incoming m x sk s) : count s = x.entries.length :=
  original_count h.data h.stable _ (count_view s s)

theorem Incoming.table (h : Incoming m x sk s) : oldEntries s = x.entries := by
  rw [oldEntries,h.count_eq]
  exact original_table h.data h.stable _ (read_row s s)

theorem Incoming.valid (h : Incoming m x sk s) :
    count s ≤ EntrySet.capacity ∧ (∀ e ∈ oldEntries s, e.Valid) ∧
      (oldEntries s).Pairwise SetEndpoint.KeyBefore := by
  rw [h.count_eq,h.table]
  exact ⟨h.data.valid.1,h.data.valid.2,h.order⟩

theorem entry_decision {tr : List Event} (entry : Entry g s)
    (run : Completed s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(stack s).Contains (stateAddress s + BitVec.ofNat 64 i))
    (h : Incoming m x sk s) (valid : req.Valid)
    (snapshot : Snapshot (stateAt m (stateAddress s)) saved)
    (writes : [input s] = req.writes) :
    Decision x req sk (stateAt m (stateAddress s)) saved
      s.mem.read t.mem.read (stateAddress s) t.regs.rax := by
  have effect := entry_update (seq := x.seq) entry run fits apart
  rw [h.table,writes] at effect
  exact original_decision h.data h.order valid snapshot h.stable effect

theorem endpoint_decision {tr : List SetEndpoint.X86_64.Event} (entry : SetEndpoint.X86_64.Entry g s)
    (run : SetEndpoint.X86_64.Completed g s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(SetEndpoint.X86_64.stack s).Contains (stateAddress s + BitVec.ofNat 64 i))
    (h : Incoming m x sk s) (valid : req.Valid)
    (snapshot : Snapshot (stateAt m (stateAddress s)) saved)
    (writes : SetEndpoint.X86_64.requestedEntries s = req.writes) :
    Decision x req sk (stateAt m (stateAddress s)) saved
      s.mem.read t.mem.read (stateAddress s) t.regs.rax := by
  have effect := endpoint_update (seq := x.seq) entry run fits apart
  rw [h.table,writes] at effect
  exact original_decision h.data h.order valid snapshot h.stable effect

end Discv5.RecordChange.X86_64
