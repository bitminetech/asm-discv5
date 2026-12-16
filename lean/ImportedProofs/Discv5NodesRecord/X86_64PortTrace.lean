import ImportedProofs.Discv5NodesRecord.X86_64Visits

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


variable {v y z : Cpu} {g : AdmitLoad l s} {h : AdmitLoad l t}

theorem PortVisit.trace {ta tb : List ENREndpoint.X86_64.Observation}
    (left : EndpointSite d s u r) (right : EndpointSite d t v r) (pc : s.rip = t.rip)
    (a : PortVisit d r g u y ta) (b : PortVisit d r h v z tb) : ta = tb := by
  obtain ⟨ea,_,da,_⟩ := a
  obtain ⟨eb,_,db,_⟩ := b
  have la : ENREndpoint.X86_64.source u = l.output.base := left.src
  have lb : ENREndpoint.X86_64.source v = l.output.base := right.src
  have same : ENREndpoint.X86_64.PublicEq u v := by
    refine ⟨by rw [left.pc,right.pc,pc],la.trans lb.symm,left.dst.trans right.dst.symm,
      left.sp.trans right.sp.symm,left.ret.trans ((congrArg (fun addr => sitePC addr 45) pc).trans right.ret.symm),
      ?_,?_,?_,?_,?_,?_⟩
    all_goals simp only [la,lb,OnAddNode.X86_64.field_view left.pub,OnAddNode.X86_64.field_view right.pub]
  have pair := X86_64.discv5_enr_endpoint.equal.publicTrace
  simp only [ENREndpoint.X86_64.requirements] at pair
  exact (pair _ _ _ _ _ _ _ _ ea eb same da db).1

theorem SelfVisit.trace {ta tb : List (Fin 14)} (pc : s.rip = t.rip)
    (a : SelfVisit d r g u y ta) (b : SelfVisit d r h v z tb) : ta = tb := by
  obtain ⟨ea,_,_,da,_,ca,_⟩ := a
  obtain ⟨eb,_,_,db,_,cb,_⟩ := b
  have same : Requirements.ByteEqual.X86_64.PublicEq (sendEqual l s.rip u) (sendEqual l t.rip v) := by
    have abi := X86_64.discv5_equal.equal.abi
    simp only [Requirements.ByteEqual.X86_64.requirements] at abi
    have left := (abi _ _ _ _ ea da).2.1
    have right := (abi _ _ _ _ eb db).2.1
    have sp := ca.sp.trans cb.sp.symm
    rw [left,right] at sp
    refine ⟨?_,rfl,rfl,rfl,?_,?_⟩
    · rw [pc]; rfl
    · have cancel := congrArg (fun n : Address => n - 8#64) sp
      simpa only [BitVec.add_sub_cancel] using cancel
    · rw [← da.2,← db.2,ca.pc,cb.pc,pc]
  have pair := X86_64.discv5_equal.equal.publicTrace
  simp only [Requirements.ByteEqual.X86_64.requirements] at pair
  exact (pair _ _ _ _ _ _ _ _ ea eb same da db).1

end Discv5.NodesRecord.X86_64
