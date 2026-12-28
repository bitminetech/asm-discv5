import Requirements.Discv5InitX86_64
import Equal.Discv5RecordBuildX86_64

namespace Discv5.Init.X86_64

set_option maxRecDepth 58000
set_option maxHeartbeats 5300000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {p : Parameters} {a b : Invocation p} {u v : ResultState}

theorem PublicCall.refl (a : Invocation p) : PublicCall a a :=
  ⟨Public.refl _,fun _ _ _ => rfl⟩

theorem PublicCall.paired (h : PublicCall a b) :
    ∃ u v, Ran a u ∧ Ran b v ∧ transcript a u = transcript b v ∧
      Agrees a u ∧ Agrees b v ∧ SameOutput a b u v := by
  obtain ⟨j,k,tr,left,right⟩ := a.access.recorded b.access h.config
  have x := left.children.result a.access
  have y := right.children.result b.access
  have same := left.observations_public right a.access b.access h.config
  refine ⟨⟨j,tr⟩,⟨k,tr⟩,left,right,?_,x.answer,y.answer,x.agree y h.config h.prior⟩
  simp only [transcript,route_public h.config,same]

theorem Invocation.run (a : Invocation p) : ∃ z, Ran a z ∧ Agrees a z := by
  obtain ⟨z,_,run,_,_,ok,_⟩ := (PublicCall.refl a).paired
  exact ⟨z,run,ok⟩

theorem Ran.returns (h : Ran a u) : Returns a u := by
  have done := Recorded.children h |>.result a.access
  exact ⟨done.abi,done.memory⟩

theorem Ran.fetches (h : Ran a u) : Fetches a u := by
  intro b member n op mem
  exact Recorded.fetch h a.access a.text a.code member mem

theorem Ran.accessible (h : Ran a u) :
    RecordChange.X86_64.Accessible a.grants (localEvents p.plan.link u.journey a.config) := by
  intro e hit
  have ok := (Recorded.protected h a.access a.rights).access e hit
  constructor
  · intro q read
    rcases ok.1 q read with shared | owned
    · exact ⟨shared.1,shared.2.1⟩
    · exact ⟨owned.1,owned.2.1⟩
  · intro q write
    have owned := ok.2.1 q write
    exact ⟨owned.1,owned.2.2⟩

theorem Ran.safe (h : Ran a u) : Safe a u :=
  ⟨h.fetches,(Recorded.children h).safe,h.accessible,Recorded.protected h a.access a.rights⟩

theorem Ran.bounded (h : Ran a u) : Bounded a u :=
  (Recorded.children h).bound

theorem Ran.concurrent (h : Ran a u) : Concurrent a u :=
  (Recorded.protected h a.access a.rights).races

theorem Ran.no_os (h : Ran a u) : NoOS a u :=
  (Recorded.protected h a.access a.rights).effects

end Discv5.Init.X86_64

namespace X86_64.discv5_init

open Discv5.Init.X86_64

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
  (And.intro equal_core _root_.X86_64.discv5_record_build.equal).1

end X86_64.discv5_init
