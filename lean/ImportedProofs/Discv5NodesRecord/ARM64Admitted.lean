import ImportedProofs.Discv5NodesRecord.ARM64Visits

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

set_option maxHeartbeats 3800000 in
theorem EndpointSite.filter_run (site : EndpointSite d s u r)
    (e : FrontLoad d s images) (g : AdmitLoad l s) (w : WriteLoad d s)
    (init : Initial l (reader s) q) (before : Unchanged l (reader u) (reader s)) :
    ∃ history t, FilterRun r q g w u history t := by
  obtain ⟨entry,b,ep,done,bound,resume,same,branch⟩ := site.check e g before
  have gate {z : State} (path : Replay s.pc (continuation s) b (gateTrace l s.pc r) z) : PortVisit d r g u z ep :=
    ⟨entry,b,done,bound,resume,same,path⟩
  rcases branch with ⟨a,path,distStart,prior,present,high⟩ | ⟨z,path,last,stable,closed,bad⟩
  case inr =>
    obtain ⟨t,exit⟩ := last.filter_exit (q := q) e stable (bad _)
    exact ⟨_,t,.port (gate path) exit closed⟩
  have first := gate path
  obtain ⟨distEntry,dst,dist,invoke,measured,steps,afterDist,mem,kept,reads,publicReads,count,range,decision⟩ :=
    distStart.screen_distance e g init prior
  have distance {z : State} (scan : Replay s.pc (continuation s) dst
      (scanStartTrace s.pc l.request.base ++ scanTrace s.pc reads (requested q (decodedId r))) z) :
      DistanceVisit d r q g a z dist reads :=
    ⟨distEntry,dst,invoke,measured,steps,afterDist,mem,kept,count,range,scan⟩
  rcases decision with ⟨hit,c,scan,eqStart,unchanged⟩ | ⟨z,scan,last,stable,bad⟩
  case inr =>
    obtain ⟨t,exit⟩ := last.filter_exit (q := q) e stable (.distance bad)
    exact ⟨_,t,.distance first (distance scan) exit ⟨⟨present,high⟩,bad,publicReads⟩⟩
  have second := distance scan
  obtain ⟨eqEntry,src,eq,compare,compared,size,afterEq,memEq,keptEq,self⟩ :=
    eqStart.screen_self e g init unchanged present high hit
  have check {z : State} (test : Replay s.pc (continuation s) src (selfTrace s.pc) z) : SelfVisit d r g c z eq :=
    ⟨eqEntry,src,compare,compared,size,afterEq,memEq,keptEq,test⟩
  rcases self with ⟨forward,z,test,next,stable⟩ | ⟨z,test,last,stable,bad⟩
  · obtain ⟨rest,t,finished⟩ := next.forward_run e w init forward stable
    exact ⟨_,t,.accepted first second (check test) next stable forward finished publicReads⟩
  · obtain ⟨t,exit⟩ := last.filter_exit (q := q) e stable (.self bad)
    exact ⟨_,t,.localId first second (check test) exit ⟨⟨present,high⟩,hit,bad,publicReads⟩⟩

end Discv5.NodesRecord.ARM64
