import ImportedProofs.Discv5NodesRecord.X86_64Admission

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}

theorem Checkpoint.screen_distance (resume : Checkpoint d s u r 49)
    (e : FrontLoad d s mode) (g : AdmitLoad l s)
    (init : Initial l (reader s) q) (before : Unchanged l (reader u) (reader s)) :
    let c := sendDistance l s.rip u
    LogDistance.X86_64.Entry g.distanceGrant c ∧
    ∃ b trace, Replay s.rip (continuation s) u (distanceTrace l s.rip) c ∧
      LogDistance.X86_64.Completed c b trace ∧ trace.length ≤ 40 ∧
      Checkpoint d s b r 52 ∧ b.mem = c.mem ∧ Unchanged l (reader b) (reader s) ∧
      ∃ reads, let tr := scanStartTrace s.rip l.request.base ++
          scanTrace s.rip reads (requested q (decodedId r))
        reads = distanceReads l q r ∧ tr.length ≤ 28 ∧
        (∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0) ∧
        ((requested q (decodedId r) = true ∧
          ∃ t, Replay s.rip (continuation s) b tr t ∧ Checkpoint d s t r 62 ∧
            Unchanged l (reader t) (reader s)) ∨
         (∃ t, Replay s.rip (continuation s) b tr t ∧ Checkpoint d s t r 96 ∧
           Unchanged l (reader t) (reader s) ∧ requested q (decodedId r) = false)) := by
  obtain ⟨entry,b,trace,path,done,count,next,memAfter,same,result⟩ :=
    resume.measure e.valid e.header e.returnSite g.distPC init before g.distance
  obtain ⟨reads,publicReads,bound,range,branch⟩ :=
    Checkpoint.filter_distance e.valid next e.header e.returnSite same
      g.exit g.hitPC g.back result
  refine ⟨entry,b,trace,path,done,count,next,memAfter,same,reads,publicReads,bound,range,?_⟩
  rcases branch with ⟨hit,t,scan,ready,_,stable⟩ | ⟨bad,t,scan,last,_,stable⟩
  · exact .inl ⟨hit,t,scan,ready,stable⟩
  · exact .inr ⟨t,scan,last,stable,bad⟩

theorem Checkpoint.screen_self (resume : Checkpoint d s u r 62)
    (e : FrontLoad d s mode) (g : AdmitLoad l s)
    (init : Initial l (reader s) q) (before : Unchanged l (reader u) (reader s))
    (endpoint : (endpointOf r).1 ≠ 0) (port : 1024 < (endpointOf r).2.port.toNat)
    (hit : requested q (decodedId r) = true) :
    let c := sendEqual l s.rip u
    Requirements.ByteEqual.X86_64.Entry g.selfGrant c ∧
    ∃ b trace, Replay s.rip (continuation s) u (equalTrace l s.rip) c ∧
      Requirements.ByteEqual.X86_64.Completed c b trace ∧ trace.length = 295 ∧
      Checkpoint d s b r 67 ∧ b.mem = c.mem ∧ Unchanged l (reader b) (reader s) ∧
      ((Forward (inputAt l (reader s) q) r ∧
         ∃ t, Replay s.rip (continuation s) b (selfTrace s.rip) t ∧ Checkpoint d s t r 69 ∧
           Unchanged l (reader t) (reader s)) ∨
       (∃ t, Replay s.rip (continuation s) b (selfTrace s.rip) t ∧ Checkpoint d s t r 96 ∧
           Unchanged l (reader t) (reader s) ∧ decodedId r = (inputAt l (reader s) q).table.localId)) := by
  obtain ⟨entry,b,trace,path,done,count,next,memAfter,same,result⟩ :=
    resume.compare_self e.valid e.header e.returnSite g.selfPC
      init before g.compareId
  refine ⟨entry,b,trace,path,done,count,next,memAfter,same,?_⟩
  rcases Checkpoint.filter_self e.valid next e.header e.returnSite same g.exit result endpoint port hit with
    ⟨forward,t,tail,ready,_,stable⟩ | ⟨bad,t,tail,last,_,stable⟩
  · exact .inl ⟨forward,t,tail,ready,stable⟩
  · exact .inr ⟨t,tail,last,stable,bad⟩

end Discv5.NodesRecord.X86_64
