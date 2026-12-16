import Proofs.Discv5NodesRecordARM64FindLoad
import Equal.Discv5CandidateFindARM64
import ImportedProofs.Discv5NodesRecord.ARM64Queue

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

theorem Buffered.inspect (init : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s))
    (forward : Forward (inputAt l (reader s) q) r)
    (resume : Buffered d s u r 93) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {idx : Nat} (slot : l.lookupIndex = some idx)
    (load : FindLoad l s) :
    let c := sendFind l s.pc u
    CandidateFind.ARM64.Entry c ∧
    ∃ t trace, Replay s.pc (continuation s) u (findTrace s.pc) c ∧
      CandidateFind.ARM64.Completed c t trace ∧
      trace.length ≤ CandidateFind.ARM64.bound ∧
      DataSame l (reader t) (reader u) ∧
      ∃ word : Address, (t.readReg64 .x0 = word) ∧
      (word ≠ 0 ↔ seenAt l (reader u) = true) ∧
      let z := findBranch s.pc t
      Replay s.pc (continuation s) t (findBranchTrace s.pc) z ∧ z.mem = t.mem ∧
      Unchanged l (reader z) (reader s) ∧
      ((Buffered d s z r 106 ∧ seenAt l (reader z) = true ∧
        Outcome resume.ok (reader s) q (reader z) none) ∨
       (Buffered d s z r 97 ∧ seenAt l (reader z) = false)) := by
  have run := Buffered.search ARM64.discv5_candidate_find.equal ARM64.discv5_equal.equal resume v h loan slot
    init before load
  generalize sendFind l s.pc u = child at run ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,same,word,value,seen⟩ := run
  have current := (same.unchanged v).trans before
  have test : word ≠ 0 ↔ seenAt l (reader t) = true := by
    rw [same.seen v slot (before.limit v init slot)]
    exact seen
  exact ⟨entry,t,trace,path,done,bound,same,word,value,seen,
    next.choose_find h loan value v init slot current forward test⟩

end Discv5.NodesRecord.ARM64
