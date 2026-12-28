import Requirements.Discv5StepRISCV64
import Equal.Discv5OnDatagramRISCV64
import Equal.Discv5RecordChangeRISCV64
import Equal.Discv5ReseedRISCV64

namespace Discv5.Step.RISCV64

set_option maxRecDepth 58000
set_option maxHeartbeats 6400000

variable {l : LinkLayout} {base : Word}
  {a b : Invocation l base} {z w : Execution} {u v : Report}

theorem Invocation.complete (a : Invocation l base) : ∃ z, Ran a z := by
  obtain ⟨t,x,y,done⟩ := a.permit.complete
  exact ⟨⟨t,x,y⟩,done⟩

theorem Ran.implements (h : Ran a z) : Implements a z := by
  have result := Completed.agrees h a.permit
  exact ⟨result,fun _ ok => result.services ok⟩

theorem Ran.returns (h : Ran a z) : Returns a z := ⟨h.exit.abi,h.exit.memory⟩

theorem Ran.log (h : Ran a z) : ∃ tr, Logged a z tr :=
  Completed.observe h a.permit a.scan

theorem Logged.safe (h : Logged a z u) : Safe a z u :=
  ⟨a.layout.bounds,a.layout.apart,Observed.data h a.permit,
    Observed.local_safe h a.permit a.layout.loans,Ran.implements (a := a) (z := z) h.record.run⟩

theorem Logged.bounded (h : Logged a z u) : Bounded a z u :=
  ⟨Observed.local_bound h a.permit a.layout.loans,stack_fits,
    fun edge _ hit => stack_fits.inside _ a.layout.room edge hit,h.safe.2.2.2.2⟩

theorem Logged.concurrent (h : Logged a z u) : Concurrent a z u :=
  ⟨Storage.disjoint a.layout.apart,h.safe.2.2.2.1.concurrent⟩

theorem Logged.effects (h : Logged a z u) : Effects a z u := by
  have result := h.safe.2.2.2.2
  refine ⟨result,?_,?_⟩
  · intro failed
    rw [h.record.result] at failed
    exact (result.1.failed failed).2
  · intro _ _ _ _ _ _ _
    exact ⟨fun h => h,fun h => h⟩

theorem SamePublic.local (pub : SamePublic a b) (h : Logged a z u) (k : Logged b w v) :
    trace a z u = trace b w v :=
  Observed.local_same h k a.permit b.permit pub.2.request

theorem SamePublic.pair (pub : SamePublic a b) : ∃ z w u v, Paired a b z w u v := by
  obtain ⟨t,v,x,y,left,right,pair⟩ := pub.2.complete a.permit b.permit
  let z : Execution := ⟨t,x,restored x⟩
  let w : Execution := ⟨v,y,restored y⟩
  obtain ⟨tr,h⟩ := Ran.log (a := a) (z := z) left
  obtain ⟨tr',k⟩ := Ran.log (a := b) (z := w) right
  exact ⟨z,w,tr,tr',h,k,pair,pub.local h k⟩

theorem SamePublic.disclosed (pub : SamePublic a b) (h : Logged a z u) (k : Logged b w v) :
    Disclosed a b z w u v := by
  have eq : u = v := Observed.same h k a.permit b.permit pub.2.request
  subst v
  exact ⟨h.safe.2.2.2.2,k.safe.2.2.2.2,rfl,rfl,fun es _ => pub.2.request.call.request.work es⟩

namespace Example

def invocation (secret : Bool) : Invocation .linuxNode 2097152 :=
  ⟨cpu secret,input secret,24,held,held,held,geometry secret,permit secret,access secret⟩

theorem inhabited : Nonempty (Invocation .linuxNode 2097152) := ⟨invocation false⟩

theorem public_inputs : SamePublic (invocation false) (invocation true) := ⟨rfl,shared⟩

theorem paired_witness :
    (invocation false).cpu.mem.read8 393224 ≠ (invocation true).cpu.mem.read8 393224 ∧
    (invocation false).input.tick.entropy ≠ (invocation true).input.tick.entropy ∧
    ∃ z w u v, Paired (invocation false) (invocation true) z w u v ∧
      u.step.status = 1 ∧ v.step.status = 1 ∧
      RolledBack (cpu false) z.final (input false) ∧ RolledBack (cpu true) w.final (input true) := by
  obtain ⟨z,w,u,v,pair⟩ := public_inputs.pair
  have first := pair.1
  have second := pair.2.1
  have one := first.record.run
  have two := second.record.run
  have small : (invocation false).input.check = .short := short false
  have small' : (invocation true).input.check = .short := short true
  refine ⟨different.1,different.2,z,w,u,v,pair,?_,?_,?_,?_⟩
  · rw [first.record.result,one.exit.result,small]; rfl
  · rw [second.record.result,two.exit.result,small']; rfl
  · exact one.rollback (permit false) (by rw [small]; decide)
  · exact two.rollback (permit true) (by rw [small']; decide)

end Example

end Discv5.Step.RISCV64

namespace RISCV64.discv5_step

open Discv5.Step.RISCV64

private theorem equal_core : Discv5.Baseline.Equal requirements where
  reference := fun _ _ _ _ h => h.implements
  abi := fun _ _ _ _ h => h.returns
  memorySafety := by
    intro _ _ a z run
    obtain ⟨tr,h⟩ := run.log
    exact ⟨tr,h,h.safe⟩
  termination := by
    intro _ _ a
    refine ⟨a.complete,?_⟩
    intro z run
    obtain ⟨tr,h⟩ := run.log
    exact ⟨tr,h,h.bounded⟩
  concurrency := by
    intro _ _ a z run
    obtain ⟨tr,h⟩ := run.log
    exact ⟨tr,h,h.safe,h.concurrent⟩
  publicTrace := fun _ _ _ _ pub => ⟨fun _ _ _ _ h k => pub.local h k,pub.pair⟩
  disclosure := fun _ _ _ _ pub _ _ _ _ h k => pub.disclosed h k
  timing := fun _ _ _ _ pub _ _ _ _ h k cost => congrArg cost (pub.local h k)
  effects := by
    intro _ _ a z run
    obtain ⟨tr,h⟩ := run.log
    exact ⟨tr,h,h.effects⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  (And.intro equal_core (And.intro _root_.RISCV64.discv5_on_datagram.equal (And.intro _root_.RISCV64.discv5_record_change.equal _root_.RISCV64.discv5_reseed.equal))).1

end RISCV64.discv5_step
