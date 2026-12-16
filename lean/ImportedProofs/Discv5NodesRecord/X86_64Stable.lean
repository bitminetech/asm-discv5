import ImportedProofs.Discv5NodesRecord.X86_64Endpoint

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



theorem DecodeResume.unchanged (resume : DecodeResume d s u) (v : l.Valid)
    (h : HeaderEntry l s) : Unchanged l (reader u) (reader s) := by
  intro a hit
  have fixed : FixedByte l a := hit
  have save : ¬(stack s).Contains a := by
    rw [saved_region h]
    exact fun k => (fixed.data v).stack v ((Layout.stack_partition v).1.2 a k)
  have frame := resume.frame a (fixed.record v) ((fixed.data v).link v) (fixed.decoder v)
    (fixed.output v) ((fixed.data v).child v)
  exact frame.trans (local_outside h.save save)

theorem request_inputs {q : Request} (v : l.Valid) (init : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s)) :
    LogDistance.X86_64.readNodeId u.mem l.request.base = q.responder ∧
    RequestAt l (reader u).byte q ∧
    (reader u).word (l.workspace.base+8#64) = l.state ∧
    (reader u).node l.selfId.base = (inputAt l (reader s) q).table.localId :=
  ⟨(before.request v init).1,(before.request v init).2,before.routing.table v init⟩

end Discv5.NodesRecord.X86_64
