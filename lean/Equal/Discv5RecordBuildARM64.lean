import Requirements.Discv5RecordBuildARM64

namespace Discv5.RecordBuild.ARM64

open Discv5.Baseline (Address)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire

variable {l : LinkLayout} {base : Address} {x : Input}

theorem scheduled_pair (a b : Invocation l base x) (ea : a.Environment) (eb : b.Environment)
    (ta tb : Nat) (same : Public a.cpu b.cpu x a.key b.key) :
    ∃ v w tr left right, a.Scheduled ea ta v tr left ∧ b.Scheduled eb tb w tr right := by
  obtain ⟨v,w,ts,fields,more,more',obs,left,right,calls,exit⟩ :=
    a.loans.resources.observed b.loans.resources a.fpcr b.fpcr ea eb ta tb same
  exact ⟨v,w,_,_,_,⟨⟨ts,fields,more,obs,left,rfl,rfl⟩,left.first_return a.loans a.continuation⟩,
    ⟨⟨ts,fields,more',obs,right,report_public calls exit ts fields obs,rfl⟩,
      right.first_return b.loans b.continuation⟩⟩

theorem Invocation.run (c : Invocation l base x) (e : c.Environment) (tick : Nat) :
    ∃ v ts fields more obs,
      Observed l (linkedDigest l base) c.authority c.fpcr c.cpu x c.key e tick v ts fields more obs ∧
      c.Scheduled e tick v (report ts fields more obs v) (accesses ts fields more obs v) := by
  obtain ⟨v,ts,fields,more,obs,h⟩ := c.loans.resources.witness c.fpcr e tick
  exact ⟨v,ts,fields,more,obs,h,⟨ts,fields,more,obs,h,rfl,rfl⟩,h.first_return c.loans c.continuation⟩

theorem layout_equal (l : LinkLayout) : Discv5.Baseline.Equal (layoutRequirements l) where
  reference := by
    intro base x c e tick
    obtain ⟨v,ts,fields,more,obs,h,ran⟩ := c.run e tick
    exact ⟨v,_,_,ran,(h.guarantees c.loans.resources).1⟩
  abi := by
    intro base x c e tick
    obtain ⟨v,ts,fields,more,obs,h,ran⟩ := c.run e tick
    exact ⟨v,_,_,ran,(h.guarantees c.loans.resources).2.1⟩
  memorySafety := by
    intro base x c e tick
    obtain ⟨v,ts,fields,more,obs,h,ran⟩ := c.run e tick
    exact ⟨v,_,_,ran,h.safe c.loans,(h.guarantees c.loans.resources).2.2.1⟩
  termination := by
    intro base x c e tick
    obtain ⟨v,ts,fields,more,obs,h,ran⟩ := c.run e tick
    exact ⟨v,_,_,ran,(h.guarantees c.loans.resources).2.2.2⟩
  concurrency := by
    intro base x c e tick
    obtain ⟨v,ts,fields,more,obs,h,ran⟩ := c.run e tick
    exact ⟨v,_,_,ran,h.race_free c.loans⟩
  disclosure := by
    intro base x c e tick
    obtain ⟨v,ts,fields,more,obs,h,ran⟩ := c.run e tick
    have result := (h.guarantees c.loans.resources).1
    exact ⟨v,_,_,ran,result,fun bad => (result.2.1 bad).2⟩
  effects := by
    intro base x c e tick
    obtain ⟨v,ts,fields,more,obs,h,ran⟩ := c.run e tick
    exact ⟨v,_,_,ran,h.no_effects c.loans⟩
  publicTrace := by
    intro base x a b
    exact scheduled_pair a b
  timing := by
    intro base x a b ea eb ta tb cost same
    obtain ⟨v,w,tr,left,right,one,two⟩ := scheduled_pair a b ea eb ta tb same
    exact ⟨v,w,tr,tr,left,right,one,two,rfl⟩

end Discv5.RecordBuild.ARM64

namespace ARM64.discv5_record_build

open Discv5.RecordBuild.ARM64 (layout_equal)

theorem equal : Discv5.Baseline.Equal requirements where
  reference layout := (layout_equal layout).reference
  abi layout := (layout_equal layout).abi
  memorySafety layout := (layout_equal layout).memorySafety
  termination layout := (layout_equal layout).termination
  concurrency layout := (layout_equal layout).concurrency
  publicTrace layout := (layout_equal layout).publicTrace
  disclosure layout := (layout_equal layout).disclosure
  timing layout := (layout_equal layout).timing
  effects layout := (layout_equal layout).effects

end ARM64.discv5_record_build
