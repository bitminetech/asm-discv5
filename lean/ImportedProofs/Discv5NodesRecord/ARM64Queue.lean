import ImportedProofs.Discv5NodesRecord.ARM64Choose

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : State}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.ARM64 (reader)

variable {r : ENRDecode.CheckedRecord}

variable {q : Request}

theorem queue_snapshot {c : State} (v : l.Valid) (init : Initial l (reader s) q)
    (before : Unchanged l (reader c) (reader s))
    (work : c.readReg64 .x0 = l.workspace.base) :
    Action.ARM64.buffer c = l.actions.base ∧
    Action.ARM64.capacity c = l.actions.size ∧
    Action.ARM64.used c = usedAt l (reader s) := by
  obtain ⟨queue,cap,used⟩ := before.action v init
  have buf : Action.ARM64.buffer c = l.actions.base := by
    rw [Action.ARM64.buffer,Action.ARM64.scratchField,work]
    exact queue
  refine ⟨buf,?_,?_⟩
  · rw [Action.ARM64.capacity,buf]
    exact cap
  · rw [Action.ARM64.used,Action.ARM64.countField,buf]
    exact used

theorem Buffered.queue (v : l.Valid) (init : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s)) :
    let c := sendEmit l s.pc u
    Action.ARM64.buffer c = l.actions.base ∧
    Action.ARM64.capacity c = l.actions.size ∧
    Action.ARM64.used c = usedAt l (reader s) := by
  intro c
  exact queue_snapshot (c := c) v init before rfl

end Discv5.NodesRecord.ARM64
