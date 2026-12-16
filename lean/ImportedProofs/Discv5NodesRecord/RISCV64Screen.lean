import ImportedProofs.Discv5NodesRecord.RISCV64Admission

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}

theorem Checkpoint.screen_distance (resume : Checkpoint d p base s u r 75)
    (e : FrontLoad d p base s linked) (g : AdmitLoad l p base s)
    (init : Initial l (reader p s) q) (before : Unchanged l (reader p u) (reader p s)) :
    let c := sendDistance l base u
    LogDistance.RISCV64.Entry (view p c) c (childPC base .distance) ∧
    ∃ b trace, BodyReplay base (link s) u (distanceTrace base) c ∧
      LogDistance.RISCV64.Completed (childPC base .distance) c b trace ∧ trace.length ≤ 315 ∧
      Checkpoint d p base s b r 80 ∧ b.mem = c.mem ∧ Unchanged l (reader p b) (reader p s) ∧
      ∃ reads, let tr := scanStartTrace base l.request.base ++
          scanTrace base reads (requested q (decodedId r))
        reads = distanceReads l q r ∧ tr.length ≤ 21 ∧
        (∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0) ∧
        ((requested q (decodedId r) = true ∧
          ∃ t, BodyReplay base (link s) b tr t ∧ Checkpoint d p base s t r 88 ∧
            Unchanged l (reader p t) (reader p s)) ∨
         (∃ t, BodyReplay base (link s) b tr t ∧ Checkpoint d p base s t r 133 ∧
           Unchanged l (reader p t) (reader p s) ∧ requested q (decodedId r) = false)) := by
  obtain ⟨entry,b,trace,word,path,done,count,next,memAfter,same,arg,result⟩ :=
    resume.measure e.valid e.header e.returnSite g.distPC init before g.distance
  obtain ⟨reads,publicReads,bound,range,branch⟩ :=
    Checkpoint.filter_distance next e.header e.returnSite same
      arg (g.count _ next.live)
      (fun a h even t k m => g.halfwords a h even t (after_local next.live k m)) result
  refine ⟨entry,b,trace,path,done,count,next,memAfter,same,reads,publicReads,bound,range,?_⟩
  rcases branch with ⟨hit,t,scan,ready,_,stable⟩ | ⟨bad,t,scan,last,_,stable⟩
  · exact .inl ⟨hit,t,scan,ready,stable⟩
  · exact .inr ⟨t,scan,last,stable,bad⟩

theorem Checkpoint.screen_self (resume : Checkpoint d p base s u r 88)
    (e : FrontLoad d p base s linked) (g : AdmitLoad l p base s)
    (init : Initial l (reader p s) q) (before : Unchanged l (reader p u) (reader p s))
    (endpoint : (endpointOf r).1 ≠ 0) (port : 1024 < (endpointOf r).2.port.toNat)
    (hit : requested q (decodedId r) = true) :
    let c := sendEqual l base u
    Requirements.ByteEqual.RISCV64.Entry (view p c) c ∧
    ∃ b trace, BodyReplay base (link s) u (equalTrace l base) c ∧
      Requirements.ByteEqual.RISCV64.Completed c b trace ∧ trace.length = 292 ∧
      Checkpoint d p base s b r 95 ∧ b.mem = c.mem ∧ Unchanged l (reader p b) (reader p s) ∧
      ((Forward (inputAt l (reader p s) q) r ∧
         ∃ t, BodyReplay base (link s) b (selfTrace base) t ∧ Checkpoint d p base s t r 96 ∧
           Unchanged l (reader p t) (reader p s)) ∨
       (∃ t, BodyReplay base (link s) b (selfTrace base) t ∧ Checkpoint d p base s t r 133 ∧
           Unchanged l (reader p t) (reader p s) ∧ decodedId r = (inputAt l (reader p s) q).table.localId)) := by
  obtain ⟨entry,b,trace,path,done,count,next,memAfter,same,result⟩ :=
    resume.compare_self e.valid e.header e.returnSite (g.selfId _ resume.live) g.selfPC
      init before g.compareId
  refine ⟨entry,b,trace,path,done,count,next,memAfter,same,?_⟩
  rcases Checkpoint.filter_self next e.header e.returnSite same result endpoint port hit with
    ⟨forward,t,tail,ready,_,stable⟩ | ⟨bad,t,tail,last,_,stable⟩
  · exact .inl ⟨forward,t,tail,ready,stable⟩
  · exact .inr ⟨t,tail,last,stable,bad⟩

end Discv5.NodesRecord.RISCV64
