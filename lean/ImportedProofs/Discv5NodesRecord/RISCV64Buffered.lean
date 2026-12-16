import ImportedProofs.Discv5NodesRecord.RISCV64Identifier
import ImportedProofs.Discv5NodesRecord.RISCV64Key
import Proofs.Discv5NodesRecordRISCV64LookupBranch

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

structure Buffered {l : Layout} (d : Descriptor l) (p : Placement) (base : Address) (s t : Machine)
    (r : ENRDecode.CheckedRecord) (i : SiteIndex) : Prop extends Checkpoint d p base s t r i where
  buffer : t.regs.get? .x20 = some l.view.base
  peer : StagedPeer l (reader p t) r

theorem Buffered.of_copies {mid t : Machine} (v : l.Valid)
    (start : Checkpoint d p base s u r 96) (finish : Checkpoint d p base s t r 111)
    (buffer : t.regs.get? .x20 = some l.view.base)
    (first : StageEffect l .identifier (reader p u) (reader p mid))
    (second : StageEffect l .key (reader p mid) (reader p t)) :
    Buffered d p base s t r 111 :=
  ⟨finish,buffer,first.peer second v start.resident.pub (accepted_key start.ok) start.result⟩

theorem Buffered.test_lookup (resume : Buffered d p base s u r 111)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s) :
    let t := lookupBranch base l.lookup u
    BodyReplay base (link s) u (lookupBranchTrace base) t ∧
      Buffered d p base s t r (lookupTarget l.lookup) ∧ t.mem = u.mem := by
  intro t
  obtain ⟨run,kept,pc⟩ := lookup_branch (resume.toCheckpoint.ready h loan) resume.pc resume.lookup
  have fixed : scanFrame t = scanFrame u := by
    unfold scanFrame spare t lookupBranch branchState
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have next := resume.toCheckpoint.after_scan fixed pc kept rfl
  have reg : t.regs.get? .x20 = u.regs.get? .x20 := by
    unfold t lookupBranch branchState
    repeat rw [read_put_other _ _ _ _ (by decide)]
  exact ⟨run,⟨next,reg.trans resume.buffer,resume.peer⟩,rfl⟩

theorem Buffered.test_find (resume : Buffered d p base s u r 115)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    {word : Address} (value : u.regs.get? .x10 = some word) :
    let t := findBranch base word u
    BodyReplay base (link s) u (findBranchTrace base) t ∧
      Buffered d p base s t r (findTarget word) ∧ t.mem = u.mem := by
  intro t
  obtain ⟨run,kept,pc⟩ := find_branch (resume.toCheckpoint.ready h loan) resume.pc value
  have fixed : scanFrame t = scanFrame u := by
    unfold scanFrame spare t findBranch branchState
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have next := resume.toCheckpoint.after_scan fixed pc kept rfl
  have reg : t.regs.get? .x20 = u.regs.get? .x20 := by
    unfold t findBranch branchState
    repeat rw [read_put_other _ _ _ _ (by decide)]
  exact ⟨run,⟨next,reg.trans resume.buffer,resume.peer⟩,rfl⟩

end Discv5.NodesRecord.RISCV64
