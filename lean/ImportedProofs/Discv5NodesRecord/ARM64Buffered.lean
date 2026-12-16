import ImportedProofs.Discv5NodesRecord.ARM64Identifier
import ImportedProofs.Discv5NodesRecord.ARM64Key
import Proofs.Discv5NodesRecordARM64LookupBranch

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

structure Buffered {l : Layout} (d : Descriptor l) (s t : State)
    (r : ENRDecode.CheckedRecord) (i : Site) : Prop extends Checkpoint d s t r i where
  buffer : t.readReg64 (.gpr 22) = l.view.base
  peer : StagedPeer l (reader t) r

theorem Buffered.of_copies {mid t : State} (v : l.Valid)
    (start : Checkpoint d s u r 80) (finish : Checkpoint d s t r 92)
    (buffer : t.readReg64 (.gpr 22) = l.view.base)
    (first : StageEffect l .identifier (reader u) (reader mid))
    (second : StageEffect l .key (reader mid) (reader t)) :
    Buffered d s t r 92 :=
  ⟨finish,buffer,first.peer second v start.resident.pub (accepted_key start.ok) start.result⟩

theorem Buffered.test_lookup (resume : Buffered d s u r 92)
    (h : HeaderEntry l s) (loan : ReturnLoad l s) :
    let t := lookupBranch s.pc u
    Replay s.pc (continuation s) u (lookupBranchTrace s.pc) t ∧
      Buffered d s t r (lookupTarget l.lookup) ∧ t.mem = u.mem := by
  intro t
  have cursor : Cursor s 92 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  obtain ⟨run,pc⟩ := lookup_branch h.save cursor
  have fixed : scanFrame t = scanFrame u := rfl
  have next := resume.toCheckpoint.after_scan fixed pc
  rw [show u.readReg64 (.gpr 21#5) = l.lookup from resume.lookup] at next
  exact ⟨run,⟨next,resume.buffer,resume.peer⟩,rfl⟩

theorem Buffered.test_find (resume : Buffered d s u r 96)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {word : Address} (value : u.readReg64 .x0 = word) :
    let t := findBranch s.pc u
    Replay s.pc (continuation s) u (findBranchTrace s.pc) t ∧
      Buffered d s t r (findTarget word) ∧ t.mem = u.mem := by
  intro t
  have cursor : Cursor s 96 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  obtain ⟨run,pc⟩ := find_branch h.save cursor
  have fixed : scanFrame t = scanFrame u := rfl
  have next := resume.toCheckpoint.after_scan fixed pc
  rw [value] at next
  exact ⟨run,⟨next,resume.buffer,resume.peer⟩,rfl⟩

end Discv5.NodesRecord.ARM64
