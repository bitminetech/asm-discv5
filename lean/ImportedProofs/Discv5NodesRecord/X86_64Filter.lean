import ImportedProofs.Discv5NodesRecord.X86_64Measure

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

theorem Checkpoint.filter_distance (v : l.Valid) (resume : Checkpoint d s u r 52)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (before : Unchanged l (reader u) (reader s))
    (exit : canonical (sitePC s.rip 96) = true)
    (hitPC : canonical (sitePC s.rip 62) = true) (back : canonical (sitePC s.rip 54) = true)
    (result : DistanceScan l u.mem.read q r u.regs.rax) :
    ∃ reads, let tr := scanStartTrace s.rip l.request.base ++
        scanTrace s.rip reads (requested q (decodedId r))
      tr.length ≤ 28 ∧
      (∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0) ∧
      ((requested q (decodedId r) = true ∧
        ∃ t, Replay s.rip (continuation s) u tr t ∧ Checkpoint d s t r 62 ∧ t.mem = u.mem ∧ Unchanged l (reader t) (reader s)) ∨
       (reference decompressKey verifySignature (inputAt l (reader s) q) l.descriptor = ignored (inputAt l (reader s) q) ∧
        ∃ t, Replay s.rip (continuation s) u (tr ++ finishTrace s) t ∧
          Restored s t ∧ t.mem = u.mem ∧ Unchanged l (reader t) (reader s))) := by
  have run := Checkpoint.decide_distance v resume h loan (inputAt l (reader s) q) exit hitPC back result
  obtain ⟨reads,steps,addresses,decision⟩ := run
  refine ⟨reads,steps,addresses,?_⟩
  rcases decision with ⟨ok,t,path,next,mem⟩ | ⟨skip,t,path,restored,mem⟩
  · exact .inl ⟨ok,t,path,next,mem,
      (unchanged_mem (l := l) mem).trans before⟩
  · exact .inr ⟨skip,t,path,restored,mem,(unchanged_mem (l := l) mem).trans before⟩

theorem Checkpoint.filter_self (v : l.Valid) (resume : Checkpoint d s u r 67)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (before : Unchanged l (reader u) (reader s)) (exit : canonical (sitePC s.rip 96) = true)
    (result : u.regs.rax = (if decodedId r = (inputAt l (reader s) q).table.localId then 1 else 0))
    (endpoint : (endpointOf r).1 ≠ 0) (port : 1024 < (endpointOf r).2.port.toNat)
    (hit : requested q (decodedId r) = true) :
    (Forward (inputAt l (reader s) q) r ∧
     ∃ t, Replay s.rip (continuation s) u (selfTrace s.rip) t ∧ Checkpoint d s t r 69 ∧ t.mem = u.mem ∧ Unchanged l (reader t) (reader s)) ∨
    (reference decompressKey verifySignature (inputAt l (reader s) q) l.descriptor = ignored (inputAt l (reader s) q) ∧
     ∃ t, Replay s.rip (continuation s) u (selfTrace s.rip ++ finishTrace s) t ∧
       Restored s t ∧ t.mem = u.mem ∧ Unchanged l (reader t) (reader s)) := by
  have run := Checkpoint.decide_self v resume h loan (inputAt l (reader s) q) exit result
  rcases run with ⟨ok,t,path,next,mem⟩ | ⟨skip,t,path,restored,mem⟩
  · exact .inl ⟨⟨endpoint,port,hit,ok⟩,t,path,next,mem,
      (unchanged_mem (l := l) mem).trans before⟩
  · exact .inr ⟨skip,t,path,restored,mem,(unchanged_mem (l := l) mem).trans before⟩

end Discv5.NodesRecord.X86_64
