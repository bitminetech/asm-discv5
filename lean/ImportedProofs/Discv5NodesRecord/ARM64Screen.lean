import ImportedProofs.Discv5NodesRecord.ARM64Admission

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}

theorem Checkpoint.screen_distance (resume : Checkpoint d s u r 61)
    (e : FrontLoad d s images) (g : AdmitLoad l s)
    (init : Initial l (reader s) q) (before : Unchanged l (reader u) (reader s)) :
    let c := sendDistance l s.pc u
    LogDistance.ARM64.Entry c ∧
    ∃ b trace, Replay s.pc (continuation s) u (distanceTrace s.pc) c ∧
      LogDistance.ARM64.Completed c b trace ∧ trace.length ≤ 40 ∧
      Checkpoint d s b r 65 ∧ b.mem = c.mem ∧ Unchanged l (reader b) (reader s) ∧
      ∃ reads, let tr := scanStartTrace s.pc l.request.base ++
          scanTrace s.pc reads (requested q (decodedId r))
        reads = distanceReads l q r ∧ tr.length ≤ 21 ∧
        (∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0) ∧
        ((requested q (decodedId r) = true ∧
          ∃ t, Replay s.pc (continuation s) b tr t ∧ Checkpoint d s t r 73 ∧
            Unchanged l (reader t) (reader s)) ∨
         (∃ t, Replay s.pc (continuation s) b tr t ∧ Checkpoint d s t r 112 ∧
           Unchanged l (reader t) (reader s) ∧ requested q (decodedId r) = false)) := by
  obtain ⟨entry,b,trace,path,done,count,next,memAfter,same,result⟩ :=
    resume.measure e.valid e.header e.returnSite init before g.distance
  obtain ⟨reads,publicReads,bound,range,branch⟩ :=
    Checkpoint.filter_distance e.valid next e.header e.returnSite same
      (next.reads _ _ g.count) (fun a h even => next.reads _ _ (g.halfwords a h even)) result
  refine ⟨entry,b,trace,path,done,count,next,memAfter,same,reads,publicReads,bound,range,?_⟩
  rcases branch with ⟨hit,t,scan,ready,_,stable⟩ | ⟨bad,t,scan,last,_,stable⟩
  · exact .inl ⟨hit,t,scan,ready,stable⟩
  · exact .inr ⟨t,scan,last,stable,bad⟩

theorem Checkpoint.screen_self (resume : Checkpoint d s u r 73)
    (e : FrontLoad d s images) (g : AdmitLoad l s)
    (init : Initial l (reader s) q) (before : Unchanged l (reader u) (reader s))
    (endpoint : (endpointOf r).1 ≠ 0) (port : 1024 < (endpointOf r).2.port.toNat)
    (hit : requested q (decodedId r) = true) :
    let c := sendEqual l s.pc u
    Requirements.ByteEqual.ARM64.Entry c ∧
    ∃ b trace, Replay s.pc (continuation s) u (equalTrace l s.pc) c ∧
      Requirements.ByteEqual.ARM64.Completed c b trace ∧ trace.length = 229 ∧
      Checkpoint d s b r 79 ∧ b.mem = c.mem ∧ Unchanged l (reader b) (reader s) ∧
      ((Forward (inputAt l (reader s) q) r ∧
         ∃ t, Replay s.pc (continuation s) b (selfTrace s.pc) t ∧ Checkpoint d s t r 80 ∧
           Unchanged l (reader t) (reader s)) ∨
       (∃ t, Replay s.pc (continuation s) b (selfTrace s.pc) t ∧ Checkpoint d s t r 112 ∧
           Unchanged l (reader t) (reader s) ∧ decodedId r = (inputAt l (reader s) q).table.localId)) := by
  obtain ⟨entry,b,trace,path,done,count,next,memAfter,same,result⟩ :=
    resume.compare_self e.valid e.header e.returnSite (resume.reads _ _ g.selfId)
      init before g.compareId
  refine ⟨entry,b,trace,path,done,count,next,memAfter,same,?_⟩
  rcases Checkpoint.filter_self e.valid next e.header e.returnSite same result endpoint port hit with
    ⟨forward,t,tail,ready,_,stable⟩ | ⟨bad,t,tail,last,_,stable⟩
  · exact .inl ⟨forward,t,tail,ready,stable⟩
  · exact .inr ⟨t,tail,last,stable,bad⟩

end Discv5.NodesRecord.ARM64
