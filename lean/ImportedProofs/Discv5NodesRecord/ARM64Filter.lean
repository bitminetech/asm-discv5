import ImportedProofs.Discv5NodesRecord.ARM64Measure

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

open Discv5.Bucket.ARM64 (stack)

variable {q : Request}

theorem Checkpoint.filter_distance (v : l.Valid) (resume : Checkpoint d s u r 65)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (before : Unchanged l (reader u) (reader s))
    (count : u.mem.canRead (l.request.base+136#64) 1 = true)
    (halfwords : ∀ a, OnAddNode.Inside (⟨a,2⟩ : Region) l.request → a.toNat % 2 = 0 →
      u.mem.canRead a 2 = true)
    (result : DistanceScan l u.mem.read8 q r (u.readReg64 .x0)) :
    ∃ reads, let tr := scanStartTrace s.pc l.request.base ++
        scanTrace s.pc reads (requested q (decodedId r))
      tr.length ≤ 21 ∧
      (∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0) ∧
      ((requested q (decodedId r) = true ∧
        ∃ t, Replay s.pc (continuation s) u tr t ∧ Checkpoint d s t r 73 ∧ t.mem = u.mem ∧ Unchanged l (reader t) (reader s)) ∨
       (reference decompressKey verifySignature (inputAt l (reader s) q) l.descriptor = ignored (inputAt l (reader s) q) ∧
        ∃ t, Replay s.pc (continuation s) u (tr ++ finishTrace s) t ∧
          Restored s t ∧ t.mem = u.mem ∧ Unchanged l (reader t) (reader s))) := by
  have run := Checkpoint.decide_distance v resume h loan (inputAt l (reader s) q) count halfwords result
  obtain ⟨reads,steps,addresses,decision⟩ := run
  refine ⟨reads,steps,addresses,?_⟩
  rcases decision with ⟨ok,t,path,next,mem⟩ | ⟨skip,t,path,restored,mem⟩
  · exact .inl ⟨ok,t,path,next,mem,
      (unchanged_mem (l := l) mem).trans before⟩
  · exact .inr ⟨skip,t,path,restored,mem,(unchanged_mem (l := l) mem).trans before⟩

theorem Checkpoint.filter_self (v : l.Valid) (resume : Checkpoint d s u r 79)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (before : Unchanged l (reader u) (reader s))
    (result : u.readReg64 .x0 = (if decodedId r = (inputAt l (reader s) q).table.localId then 1 else 0))
    (endpoint : (endpointOf r).1 ≠ 0) (port : 1024 < (endpointOf r).2.port.toNat)
    (hit : requested q (decodedId r) = true) :
    (Forward (inputAt l (reader s) q) r ∧
     ∃ t, Replay s.pc (continuation s) u (selfTrace s.pc) t ∧ Checkpoint d s t r 80 ∧ t.mem = u.mem ∧ Unchanged l (reader t) (reader s)) ∨
    (reference decompressKey verifySignature (inputAt l (reader s) q) l.descriptor = ignored (inputAt l (reader s) q) ∧
     ∃ t, Replay s.pc (continuation s) u (selfTrace s.pc ++ finishTrace s) t ∧
       Restored s t ∧ t.mem = u.mem ∧ Unchanged l (reader t) (reader s)) := by
  have run := Checkpoint.decide_self v resume h loan (inputAt l (reader s) q) result
  rcases run with ⟨ok,t,path,next,mem⟩ | ⟨skip,t,path,restored,mem⟩
  · exact .inl ⟨⟨endpoint,port,hit,ok⟩,t,path,next,mem,
      (unchanged_mem (l := l) mem).trans before⟩
  · exact .inr ⟨skip,t,path,restored,mem,(unchanged_mem (l := l) mem).trans before⟩

end Discv5.NodesRecord.ARM64
