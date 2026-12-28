import Requirements.Discv5InitRISCV64
import Equal.Discv5RecordBuildRISCV64
import Equal.Discv5ReseedRISCV64

namespace Discv5.Init.RISCV64

set_option maxRecDepth 58000
set_option maxHeartbeats 5300000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {p : Parameters} {a b : Invocation p} {u v : ResultState}

theorem PublicCall.refl (a : Invocation p) : PublicCall a a :=
  ⟨Public.refl _,fun _ _ _ => rfl⟩

theorem PublicCall.paired (h : PublicCall a b) :
    ∃ u v, Ran a u ∧ Ran b v ∧ transcript a u = transcript b v ∧
      Agrees a u ∧ Agrees b v ∧ SameOutput a b u v := by
  obtain ⟨j,k,tr,calls,left,right,same,x,y⟩ := a.hardware.traces b.hardware h.config
  obtain ⟨m,one⟩ := left.reached
  obtain ⟨n,two⟩ := right.reached
  refine ⟨⟨j,tr,calls,m⟩,⟨k,tr,calls,n⟩,⟨left,one⟩,⟨right,two⟩,?_,x.answer,y.answer,
    x.agree y h.config h.prior⟩
  simp only [transcript,route_public h.config,same]

theorem Invocation.run (a : Invocation p) : ∃ z, Ran a z ∧ Agrees a z := by
  obtain ⟨z,_,run,_,_,ok,_⟩ := (PublicCall.refl a).paired
  exact ⟨z,run,ok⟩

theorem Ran.returns (h : Ran a u) : Returns a u := by
  have done := h.1.result
  exact ⟨done.abi,done.memory⟩

theorem Ran.fetches (h : Ran a u) : Fetches a u := by
  intro b member op mem
  exact h.1.recorded.fetch a.boot.access a.boot.text a.boot.code member mem

theorem Ran.safe (h : Ran a u) : Safe a u :=
  ⟨h.fetches,h.2.safe p.common,h.2.preserved p.common,h.1.within⟩

theorem Ran.bounded (h : Ran a u) : Bounded a u :=
  h.1.recorded.children.bound

theorem Ran.concurrent (h : Ran a u) : Concurrent a u :=
  h.1.within

theorem Ran.no_os (h : Ran a u) : NoOS a u :=
  (h.2.preserved p.common).effects

end Discv5.Init.RISCV64

namespace RISCV64.discv5_init

open Discv5.Init.RISCV64

private theorem equal_core : Discv5.Baseline.Equal requirements where
  reference := fun _ a => a.run
  abi := by
    intro p a
    obtain ⟨z,h,_⟩ := a.run
    exact ⟨z,h,h.returns⟩
  memorySafety := by
    intro p a
    obtain ⟨z,h,_⟩ := a.run
    exact ⟨z,h,h.safe⟩
  termination := by
    intro p a
    obtain ⟨z,h,_⟩ := a.run
    exact ⟨z,h,h.bounded⟩
  concurrency := by
    intro p a
    obtain ⟨z,h,_⟩ := a.run
    exact ⟨z,h,h.safe,h.concurrent⟩
  publicTrace := by
    intro p a b same
    obtain ⟨u,v,one,two,eq,_⟩ := same.paired
    exact ⟨u,v,one,two,eq⟩
  disclosure := by
    intro p a b same
    obtain ⟨u,v,one,two,_,agreement⟩ := same.paired
    exact ⟨u,v,one,two,agreement⟩
  timing := by
    intro p a b cost same
    obtain ⟨u,v,one,two,eq,_⟩ := same.paired
    exact ⟨u,v,one,two,congrArg cost eq⟩
  effects := by
    intro p a
    obtain ⟨z,h,agreement⟩ := a.run
    exact ⟨z,h,agreement,h.no_os⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  (And.intro equal_core (And.intro _root_.RISCV64.discv5_record_build.equal (And.intro _root_.RISCV64.discv5_reseed.equal (@rfl _ (@Discv5.Init.RISCV64.Resources.pair))))).1

end RISCV64.discv5_init
