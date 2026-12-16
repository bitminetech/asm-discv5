import ImportedProofs.Discv5NodesRecord.X86_64Commit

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

theorem Buffered.choose_lookup (resume : Buffered d s u r 78)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (exit : canonical (sitePC s.rip 92) = true)
    (v : l.Valid) (before : Unchanged l (reader u) (reader s))
    (forward : Forward (inputAt l (reader s) q) r) :
    let t := lookupBranch s.rip u
    Replay s.rip (continuation s) u (lookupBranchTrace s.rip) t ∧ t.mem = u.mem ∧
      Unchanged l (reader t) (reader s) ∧
      ((l.lookupIndex = none ∧ Buffered d s t r 92 ∧
        Outcome resume.ok (reader s) q (reader t) none) ∨
       (∃ idx, l.lookupIndex = some idx ∧ Buffered d s t r 80)) := by
  intro t
  obtain ⟨path,next,mem⟩ := resume.test_lookup h loan exit
  refine ⟨path,mem,before,?_⟩
  cases slot : l.lookupIndex with
  | none =>
    have addr : l.lookup = 0 := by simp [Layout.lookup,slot]
    rw [show lookupTarget l.lookup = 92 by rw [addr]; rfl] at next
    exact .inl ⟨rfl,next,Outcome.absent resume.ok forward slot⟩
  | some idx =>
    have nz : l.lookup ≠ 0#64 := (Layout.lookup_bounds v slot).2.2.2.1
    rw [lookupTarget,if_pos nz] at next
    exact .inr ⟨idx,rfl,next⟩

theorem Buffered.choose_find (resume : Buffered d s u r 83)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (exit : canonical (sitePC s.rip 92) = true)
    {word : Address} (value : u.regs.rax = word)
    (v : l.Valid) (init : Initial l (reader s) q)
    {idx : Nat} (slot : l.lookupIndex = some idx)
    (before : Unchanged l (reader u) (reader s))
    (forward : Forward (inputAt l (reader s) q) r)
    (seen : word ≠ 0 ↔ seenAt l (reader u) = true) :
    let t := findBranch s.rip u
    Replay s.rip (continuation s) u (findBranchTrace s.rip) t ∧ t.mem = u.mem ∧
      Unchanged l (reader t) (reader s) ∧
      ((Buffered d s t r 92 ∧ seenAt l (reader t) = true ∧
        Outcome resume.ok (reader s) q (reader t) none) ∨
       (Buffered d s t r 85 ∧ seenAt l (reader t) = false)) := by
  intro t
  obtain ⟨path,next,mem⟩ := resume.test_find h loan exit value
  refine ⟨path,mem,before,?_⟩
  by_cases present : word = 0#64
  · rw [findTarget,if_pos present] at next
    have absent : seenAt l (reader u) = false :=
      Bool.eq_false_iff.mpr (fun yes => (seen.mpr yes) present)
    exact .inr ⟨next,absent⟩
  · rw [findTarget,if_neg present] at next
    exact .inl ⟨next,seen.mp present,Outcome.known resume.ok forward v init slot before resume.peer (seen.mp present)⟩

end Discv5.NodesRecord.X86_64
