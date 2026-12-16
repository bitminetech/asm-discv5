import ImportedProofs.Discv5NodesRecord.RISCV64Choose

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}

variable {q : Request}

theorem queue_snapshot {c : Machine} (v : l.Valid) (init : Initial l (reader p s) q)
    (before : Unchanged l (reader p c) (reader p s))
    (work : Action.RISCV64.argScratch c = l.workspace.base) :
    Action.RISCV64.buffer p c = l.actions.base ∧
    Action.RISCV64.capacity p c = l.actions.size ∧
    Action.RISCV64.used p c = usedAt l (reader p s) := by
  obtain ⟨queue,cap,used⟩ := before.action v init
  have buf : Action.RISCV64.buffer p c = l.actions.base := by
    rw [Action.RISCV64.buffer,Action.RISCV64.scratchField,work]
    exact queue
  refine ⟨buf,?_,?_⟩
  · rw [Action.RISCV64.capacity,buf]
    exact cap
  · rw [Action.RISCV64.used,Action.RISCV64.countField,buf]
    exact used

theorem Buffered.queue (v : l.Valid) (init : Initial l (reader p s) q)
    (before : Unchanged l (reader p u) (reader p s)) :
    let c := sendEmit l base u
    Action.RISCV64.buffer p c = l.actions.base ∧
    Action.RISCV64.capacity p c = l.actions.size ∧
    Action.RISCV64.used p c = usedAt l (reader p s) := by
  intro c
  have work : c.regs.get? .x10 = some l.workspace.base := by
    simp only [c,sendEmit,called]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact advance_value _ _ _ _ (by decide)
  exact queue_snapshot (c := c) v init before (by simp [Action.RISCV64.argScratch,work])

end Discv5.NodesRecord.RISCV64
