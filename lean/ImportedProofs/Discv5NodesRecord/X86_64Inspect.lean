import Proofs.Discv5NodesRecordX86_64FindLoad
import Equal.Discv5CandidateFindX86_64
import ImportedProofs.Discv5NodesRecord.X86_64Queue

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

theorem Buffered.inspect (init : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s))
    (forward : Forward (inputAt l (reader s) q) r)
    (exit : canonical (sitePC s.rip 92) = true)
    (resume : Buffered d s u r 80) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {idx : Nat} (slot : l.lookupIndex = some idx)
    {auth : CandidateFind.X86_64.Authority} (valid : canonical (childPC s.rip .find) = true)
    (load : FindLoad l auth s) :
    let c := sendFind l s.rip u
    CandidateFind.X86_64.Entry auth c ∧
    ∃ t trace, Replay s.rip (continuation s) u (findTrace l s.rip) c ∧
      CandidateFind.X86_64.Completed c t trace ∧
      trace.length ≤ CandidateFind.X86_64.bound ∧
      DataSame l (reader t) (reader u) ∧
      ∃ word : Address, (t.regs.rax = word) ∧
      (word ≠ 0 ↔ seenAt l (reader u) = true) ∧
      let z := findBranch s.rip t
      Replay s.rip (continuation s) t (findBranchTrace s.rip) z ∧ z.mem = t.mem ∧
      Unchanged l (reader z) (reader s) ∧
      ((Buffered d s z r 92 ∧ seenAt l (reader z) = true ∧
        Outcome resume.ok (reader s) q (reader z) none) ∨
       (Buffered d s z r 85 ∧ seenAt l (reader z) = false)) := by
  have run := Buffered.search X86_64.discv5_candidate_find.equal resume v h loan slot
    valid (before.limit v init slot) init before load
  generalize sendFind l s.rip u = child at run ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,same,word,value,seen⟩ := run
  have current := (same.unchanged v).trans before
  have test : word ≠ 0 ↔ seenAt l (reader t) = true := by
    rw [same.seen v slot (before.limit v init slot)]
    exact seen
  exact ⟨entry,t,trace,path,done,bound,same,word,value,seen,
    next.choose_find h loan exit value v init slot current forward test⟩

end Discv5.NodesRecord.X86_64
