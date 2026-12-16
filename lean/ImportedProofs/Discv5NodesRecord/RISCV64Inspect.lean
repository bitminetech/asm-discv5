import Proofs.Discv5NodesRecordRISCV64FindLoad
import Equal.Discv5CandidateFindRISCV64
import ImportedProofs.Discv5NodesRecord.RISCV64Queue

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

theorem Buffered.inspect (init : Initial l (reader p s) q)
    (before : Unchanged l (reader p u) (reader p s))
    (forward : Forward (inputAt l (reader p s) q) r)
    (resume : Buffered d p base s u r 112) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    {idx : Nat} (slot : l.lookupIndex = some idx)
    (aligned : Sail.BitVec.access (childPC base .find) 0 = 0#1)
    (disjoint : ∀ a b, DataByte l a → l.childStack.Contains b → p.physical a ≠ p.physical b)
    (load : FindLoad l p s base) :
    let c := sendFind l base u
    CandidateFind.RISCV64.Entry p c (childPC base .find) ∧
    ∃ t trace, BodyReplay base (link s) u (findTrace base) c ∧
      CandidateFind.RISCV64.Completed (childPC base .find) c t trace ∧
      trace.length ≤ CandidateFind.RISCV64.bound ∧
      DataSame l (reader p t) (reader p u) ∧
      ∃ word : Address, (t.regs.get? .x10 = some word) ∧
      (word ≠ 0 ↔ seenAt l (reader p u) = true) ∧
      let z := findBranch base word t
      BodyReplay base (link s) t (findBranchTrace base) z ∧ z.mem = t.mem ∧
      Unchanged l (reader p z) (reader p s) ∧
      ((Buffered d p base s z r 125 ∧ seenAt l (reader p z) = true ∧
        Outcome resume.ok (reader p s) q (reader p z) none) ∨
       (Buffered d p base s z r 116 ∧ seenAt l (reader p z) = false)) := by
  have run := Buffered.search RISCV64.discv5_candidate_find.equal resume v h loan slot
    aligned disjoint init before load
  generalize sendFind l base u = child at run ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,same,word,value,seen⟩ := run
  have current := (same.unchanged v).trans before
  have test : word ≠ 0 ↔ seenAt l (reader p t) = true := by
    rw [same.seen v slot (before.limit v init slot)]
    exact seen
  exact ⟨entry,t,trace,path,done,bound,same,word,value,seen,
    next.choose_find h loan value v init slot current forward test⟩

end Discv5.NodesRecord.RISCV64
