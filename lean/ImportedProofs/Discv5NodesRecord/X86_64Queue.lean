import ImportedProofs.Discv5NodesRecord.X86_64Choose

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

open Discv5.OnAddNode.X86_64 (reader)

variable {r : ENRDecode.CheckedRecord}

variable {q : Request}

theorem queue_snapshot {c : Cpu} (v : l.Valid) (init : Initial l (reader s) q)
    (before : Unchanged l (reader c) (reader s))
    (work : c.regs.rdi = l.workspace.base) :
    Action.X86_64.buffer c = l.actions.base ∧
    Action.X86_64.capacity c = l.actions.size ∧
    Action.X86_64.used c = usedAt l (reader s) := by
  obtain ⟨queue,cap,used⟩ := before.action v init
  have buf : Action.X86_64.buffer c = l.actions.base := by
    rw [Action.X86_64.buffer,Action.X86_64.scratchField,work]
    exact queue
  refine ⟨buf,?_,?_⟩
  · rw [Action.X86_64.capacity,buf]
    exact cap
  · rw [Action.X86_64.used,Action.X86_64.countField,buf]
    exact used

theorem Buffered.queue (resume : Buffered d s u r 85)
    (h : HeaderEntry l s) (v : l.Valid) (init : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s)) :
    let c := sendEmit l s.rip u
    Action.X86_64.buffer c = l.actions.base ∧
    Action.X86_64.capacity c = l.actions.size ∧
    Action.X86_64.used c = usedAt l (reader s) := by
  intro c
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have pushed : Linked l u c (sitePC s.rip 87) :=
    congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 87)) link
  have work : c.regs.rdi = l.workspace.base := rfl
  generalize hc : sendEmit l s.rip u = child
  change c = child at hc
  rw [hc] at work pushed ⊢
  have same : DataSame l (reader child) (reader u) :=
    fun a hit => pushed.outside v h.target a (hit.link v)
  exact queue_snapshot (c := child) v init ((same.unchanged v).trans before) work

end Discv5.NodesRecord.X86_64
