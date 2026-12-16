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


open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
variable {v y z : Machine} {g : AdmitLoad l p base s} {h : AdmitLoad l p base t}

theorem PortVisit.trace {ta tb : List ENREndpoint.RISCV64.Observation}
    (left : EndpointSite d p base s u r) (right : EndpointSite d p base t v r)
    (a : PortVisit d r g u y ta) (b : PortVisit d r h v z tb) : ta = tb := by
  obtain ⟨ea,_,da,_⟩ := a
  obtain ⟨eb,_,db,_⟩ := b
  have la : ENREndpoint.RISCV64.source u = l.output.base := by simp [ENREndpoint.RISCV64.source,left.src]
  have lb : ENREndpoint.RISCV64.source v = l.output.base := by simp [ENREndpoint.RISCV64.source,right.src]
  have same : ENREndpoint.RISCV64.PublicEq u v (endpointPlacement p u) (endpointPlacement p v) := by
    refine ⟨?_,?_,la.trans lb.symm,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [ENREndpoint.RISCV64.pc,left.pc,right.pc]
    · simp [ENREndpoint.RISCV64.link,left.ret,right.ret]
    · simp [ENREndpoint.RISCV64.destination,left.dst,right.dst]
    all_goals
      simp only [la,lb,show (endpointPlacement p u).mapping = view p u from rfl,
        show (endpointPlacement p v).mapping = view p v from rfl,
        OnAddNode.RISCV64.field_view left.pub,OnAddNode.RISCV64.field_view right.pub]
  have pair := RISCV64.discv5_enr_endpoint.equal.publicTrace
  simp only [ENREndpoint.RISCV64.requirements] at pair
  exact (pair _ _ _ _ _ _ _ _ ea eb same da db).1

private theorem compare_args (l : Layout) (base : Address) (s : Machine) :
    let c := sendEqual l base s
    c.regs.get? .x1 = some (sitePC base 95) ∧
      c.regs.get? .x10 = some l.selfId.base ∧ c.regs.get? .x11 = some l.output.base ∧
      c.regs.get? .x12 = some 32#64 := by
  intro c
  refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_⟩
  all_goals
    unfold c sendEqual called
    dsimp only
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)

theorem SelfVisit.trace {ta tb : List Model.ByteEqual.RISCV64.Observation}
    (a : SelfVisit d r g u y ta) (b : SelfVisit d r h v z tb) : ta = tb := by
  obtain ⟨ea,_,_,da,_,ca,_⟩ := a
  obtain ⟨eb,_,_,db,_,cb,_⟩ := b
  have same : Requirements.ByteEqual.RISCV64.PublicEq (sendEqual l base u) (sendEqual l base v) := by
    obtain ⟨lr,ll,ls,ln⟩ := compare_args l base u
    obtain ⟨rr,rl,rs,rn⟩ := compare_args l base v
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [Model.ByteEqual.RISCV64.pc,sendEqual,called,read_put]
    · simp [Model.ByteEqual.RISCV64.left,ll,rl]
    · simp [Model.ByteEqual.RISCV64.right,ls,rs]
    · simp [Requirements.ByteEqual.RISCV64.count,Model.ByteEqual.RISCV64.remaining,ln,rn]
    · simp [Model.ByteEqual.RISCV64.link,lr,rr]
  have pair := RISCV64.discv5_equal.equal.publicTrace
  simp only [Requirements.ByteEqual.RISCV64.requirements] at pair
  exact pair _ _ _ _ _ _ _ _ ea eb same da db

end Discv5.NodesRecord.RISCV64
