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


variable {v y z : State} {g : AdmitLoad l s} {h : AdmitLoad l t}

theorem PortVisit.trace {ta tb : List ENREndpoint.ARM64.Observation}
    (left : EndpointSite d s u r) (right : EndpointSite d t v r) (pc : s.pc = t.pc)
    (a : PortVisit d r g u y ta) (b : PortVisit d r h v z tb) : ta = tb := by
  obtain ⟨ea,_,da,_⟩ := a
  obtain ⟨eb,_,db,_⟩ := b
  have la : ENREndpoint.ARM64.source u = l.output.base := left.src
  have lb : ENREndpoint.ARM64.source v = l.output.base := right.src
  have same : ENREndpoint.ARM64.PublicEq u v := by
    refine ⟨by rw [left.pc,right.pc,pc],la.trans lb.symm,left.dst.trans right.dst.symm,
      left.ret.trans ((congrArg (fun addr => sitePC addr 55) pc).trans right.ret.symm),
      ?_,?_,?_,?_,?_,?_⟩
    all_goals simp only [la,lb,OnAddNode.ARM64.field_view left.pub,OnAddNode.ARM64.field_view right.pub]
  have pair := ARM64.discv5_enr_endpoint.equal.publicTrace
  simp only [ENREndpoint.ARM64.requirements] at pair
  exact (pair _ _ _ _ _ _ ea eb same da db).1

theorem SelfVisit.trace {ta tb : List Model.ByteEqual.ARM64.Observation} (pc : s.pc = t.pc)
    (a : SelfVisit d r g u y ta) (b : SelfVisit d r h v z tb) : ta = tb := by
  obtain ⟨ea,_,_,da,_,ca,_⟩ := a
  obtain ⟨eb,_,_,db,_,cb,_⟩ := b
  have same : Requirements.ByteEqual.ARM64.PublicEq (sendEqual l s.pc u) (sendEqual l t.pc v) := by
    rw [pc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have pair := ARM64.discv5_equal.equal.publicTrace
  simp only [Requirements.ByteEqual.ARM64.requirements] at pair
  exact pair _ _ _ _ _ _ ea eb same da db

end Discv5.NodesRecord.ARM64
