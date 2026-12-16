import ImportedProofs.Discv5NodesRecord.X86_64Identifier
import ImportedProofs.Discv5NodesRecord.X86_64Key
import Proofs.Discv5NodesRecordX86_64LookupBranch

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

structure Buffered {l : Layout} (d : Descriptor l) (s t : Cpu)
    (r : ENRDecode.CheckedRecord) (i : Site) : Prop extends Checkpoint d s t r i where
  buffer : t.regs.r13 = l.view.base
  peer : StagedPeer l (reader t) r

theorem Buffered.of_copies {mid t : Cpu} (v : l.Valid)
    (start : Checkpoint d s u r 69) (finish : Checkpoint d s t r 78)
    (buffer : t.regs.r13 = l.view.base)
    (first : StageEffect l .identifier (reader u) (reader mid))
    (second : StageEffect l .key (reader mid) (reader t)) :
    Buffered d s t r 78 :=
  ⟨finish,buffer,first.peer second v start.resident.pub (accepted_key start.ok) start.result⟩

theorem Buffered.test_lookup (resume : Buffered d s u r 78)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (exit : canonical (sitePC s.rip 92) = true) :
    let t := lookupBranch s.rip u
    Replay s.rip (continuation s) u (lookupBranchTrace s.rip) t ∧
      Buffered d s t r (lookupTarget l.lookup) ∧ t.mem = u.mem := by
  intro t
  have cursor : Cursor s 78 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  obtain ⟨run,pc⟩ := lookup_branch h.save cursor exit
  have fixed : scanFrame t = scanFrame u := rfl
  have next := resume.toCheckpoint.after_scan fixed pc
  rw [resume.lookup] at next
  exact ⟨run,⟨next,resume.buffer,resume.peer⟩,rfl⟩

theorem Buffered.test_find (resume : Buffered d s u r 83)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (exit : canonical (sitePC s.rip 92) = true)
    {word : Address} (value : u.regs.rax = word) :
    let t := findBranch s.rip u
    Replay s.rip (continuation s) u (findBranchTrace s.rip) t ∧
      Buffered d s t r (findTarget word) ∧ t.mem = u.mem := by
  intro t
  have cursor : Cursor s 83 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  obtain ⟨run,pc⟩ := find_branch h.save cursor exit
  have fixed : scanFrame t = scanFrame u := rfl
  have next := resume.toCheckpoint.after_scan fixed pc
  rw [value] at next
  exact ⟨run,⟨next,resume.buffer,resume.peer⟩,rfl⟩

end Discv5.NodesRecord.X86_64
