import ImportedProofs.Discv5NodesRecord.RISCV64Visits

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

set_option maxHeartbeats 3800000 in
theorem EndpointSite.filter_run (site : EndpointSite d p base s u r)
    (e : FrontLoad d p base s linked) (g : AdmitLoad l p base s) (w : WriteLoad d p base s)
    (init : Initial l (reader p s) q) (before : Unchanged l (reader p u) (reader p s)) :
    ∃ history t, FilterRun r q g w u history t := by
  obtain ⟨entry,b,ep,done,bound,resume,same,branch⟩ := site.check e g before
  have gate {z : Machine} (path : BodyReplay base (link s) b (gateTrace l base r) z) : PortVisit d r g u z ep :=
    ⟨entry,b,done,bound,resume,same,path⟩
  rcases branch with ⟨a,path,distStart,prior,present,high⟩ | ⟨z,path,last,stable,closed,bad⟩
  case inr =>
    obtain ⟨t,exit⟩ := last.filter_exit (q := q) e stable (bad _)
    exact ⟨_,t,.port (gate path) exit closed⟩
  have first := gate path
  obtain ⟨distEntry,dst,dist,invoke,measured,steps,afterDist,mem,kept,reads,publicReads,count,range,decision⟩ :=
    distStart.screen_distance e g init prior
  have distance {z : Machine} (scan : BodyReplay base (link s) dst
      (scanStartTrace base l.request.base ++ scanTrace base reads (requested q (decodedId r))) z) :
      DistanceVisit d r q g a z dist reads :=
    ⟨distEntry,dst,invoke,measured,steps,afterDist,mem,kept,count,range,scan⟩
  rcases decision with ⟨hit,c,scan,eqStart,unchanged⟩ | ⟨z,scan,last,stable,bad⟩
  case inr =>
    obtain ⟨t,exit⟩ := last.filter_exit (q := q) e stable (.distance bad)
    exact ⟨_,t,.distance first (distance scan) exit ⟨⟨present,high⟩,bad,publicReads⟩⟩
  have second := distance scan
  obtain ⟨eqEntry,src,eq,compare,compared,size,afterEq,memEq,keptEq,self⟩ :=
    eqStart.screen_self e g init unchanged present high hit
  have check {z : Machine} (test : BodyReplay base (link s) src (selfTrace base) z) : SelfVisit d r g c z eq :=
    ⟨eqEntry,src,compare,compared,size,afterEq,memEq,keptEq,test⟩
  rcases self with ⟨forward,z,test,next,stable⟩ | ⟨z,test,last,stable,bad⟩
  · obtain ⟨rest,t,finished⟩ := next.forward_run e g w init forward stable
    exact ⟨_,t,.accepted first second (check test) next stable forward finished publicReads⟩
  · obtain ⟨t,exit⟩ := last.filter_exit (q := q) e stable (.self bad)
    exact ⟨_,t,.localId first second (check test) exit ⟨⟨present,high⟩,hit,bad,publicReads⟩⟩

end Discv5.NodesRecord.RISCV64
