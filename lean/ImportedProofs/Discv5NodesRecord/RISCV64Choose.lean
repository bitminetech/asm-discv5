import ImportedProofs.Discv5NodesRecord.RISCV64Commit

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

theorem Buffered.choose_lookup (resume : Buffered d p base s u r 111)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (v : l.Valid) (before : Unchanged l (reader p u) (reader p s))
    (forward : Forward (inputAt l (reader p s) q) r) :
    let t := lookupBranch base l.lookup u
    BodyReplay base (link s) u (lookupBranchTrace base) t ∧ t.mem = u.mem ∧
      Unchanged l (reader p t) (reader p s) ∧
      ((l.lookupIndex = none ∧ Buffered d p base s t r 125 ∧
        Outcome resume.ok (reader p s) q (reader p t) none) ∨
       (∃ idx, l.lookupIndex = some idx ∧ Buffered d p base s t r 112)) := by
  intro t
  obtain ⟨path,next,mem⟩ := resume.test_lookup h loan
  refine ⟨path,mem,before,?_⟩
  cases slot : l.lookupIndex with
  | none =>
    have addr : l.lookup = 0 := by simp [Layout.lookup,slot]
    rw [show lookupTarget l.lookup = 125 by rw [addr]; rfl] at next
    exact .inl ⟨rfl,next,Outcome.absent resume.ok forward slot⟩
  | some idx =>
    have nz : l.lookup ≠ 0#64 := (Layout.lookup_bounds v slot).2.2.2.1
    rw [lookupTarget,if_pos nz] at next
    exact .inr ⟨idx,rfl,next⟩

theorem Buffered.choose_find (resume : Buffered d p base s u r 115)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    {word : Address} (value : u.regs.get? .x10 = some word)
    (v : l.Valid) (init : Initial l (reader p s) q)
    {idx : Nat} (slot : l.lookupIndex = some idx)
    (before : Unchanged l (reader p u) (reader p s))
    (forward : Forward (inputAt l (reader p s) q) r)
    (seen : word ≠ 0 ↔ seenAt l (reader p u) = true) :
    let t := findBranch base word u
    BodyReplay base (link s) u (findBranchTrace base) t ∧ t.mem = u.mem ∧
      Unchanged l (reader p t) (reader p s) ∧
      ((Buffered d p base s t r 125 ∧ seenAt l (reader p t) = true ∧
        Outcome resume.ok (reader p s) q (reader p t) none) ∨
       (Buffered d p base s t r 116 ∧ seenAt l (reader p t) = false)) := by
  intro t
  obtain ⟨path,next,mem⟩ := resume.test_find h loan value
  refine ⟨path,mem,before,?_⟩
  by_cases present : word = 0#64
  · rw [findTarget,if_pos present] at next
    have absent : seenAt l (reader p u) = false :=
      Bool.eq_false_iff.mpr (fun yes => (seen.mpr yes) present)
    exact .inr ⟨next,absent⟩
  · rw [findTarget,if_neg present] at next
    exact .inl ⟨next,seen.mp present,Outcome.known resume.ok forward v init slot before resume.peer (seen.mp present)⟩

end Discv5.NodesRecord.RISCV64
