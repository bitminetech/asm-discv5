import Requirements.Discv5RecordBuildRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input}

theorem scheduled_pair (a b : Invocation l layout p x) (ea : a.Environment) (eb : b.Environment)
    (ta tb : Nat) (same : Public a.cpu b.cpu x a.key b.key) :
    ∃ v w out next trace, a.Scheduled ea ta v out trace ∧ b.Scheduled eb tb w next trace := by
  obtain ⟨v,w,out,next,ts,fields,more,more',obs,left,right,calls,exit⟩ :=
    (a.entry ea).observed (b.entry eb) ea.peers eb.peers ta tb same
  have equal := accesses_public calls exit ts fields obs
  refine ⟨v,w,out,next,_,⟨⟨ts,fields,more,obs,left,rfl⟩,left.first_return (a.entry ea) a.loans⟩,?_⟩
  rw [equal]
  exact ⟨⟨ts,fields,more',obs,right,rfl⟩,right.first_return (b.entry eb) b.loans⟩

theorem Invocation.run (c : Invocation l layout p x) (e : c.Environment) (tick : Nat) :
    ∃ v out ts fields more obs, Observed layout p l c.cpu c.entered x c.key e.memory e.peers tick
      v out ts fields more obs ∧ c.Scheduled e tick v out (accesses l v ts fields more obs) := by
  obtain ⟨v,out,ts,fields,more,obs,h⟩ := (c.entry e).witness e.peers tick
  exact ⟨v,out,ts,fields,more,obs,h,⟨ts,fields,more,obs,h,rfl⟩,h.first_return (c.entry e) c.loans⟩

theorem layout_equal (l : LinkLayout) : Discv5.Baseline.Equal (layoutRequirements l) where
  reference := by
    intro layout p x c e tick
    obtain ⟨v,out,ts,fields,more,obs,h,ran⟩ := c.run e tick
    exact ⟨v,out,_,ran,(h.guarantees (c.entry e)).1⟩
  abi := by
    intro layout p x c e tick
    obtain ⟨v,out,ts,fields,more,obs,h,ran⟩ := c.run e tick
    obtain ⟨view,abi,sys,_⟩ := h.execution.platform
    exact ⟨v,out,_,ran,view,abi,sys⟩
  memorySafety := by
    intro layout p x c e tick
    obtain ⟨v,out,ts,fields,more,obs,h,ran⟩ := c.run e tick
    obtain ⟨_,⟨_,_,_,frame,_⟩,same,_,_,ret,_⟩ := h.guarantees (c.entry e)
    exact ⟨v,out,_,ran,h.safe (c.entry e) c.loans,frame,ret.ready.perms,
      fun q seen => same q (c.resources.boundary.seen q seen)⟩
  termination := by
    intro layout p x c e tick
    obtain ⟨v,out,ts,fields,more,obs,h,ran⟩ := c.run e tick
    exact ⟨v,out,_,ran,(h.guarantees (c.entry e)).2.2.2⟩
  concurrency := by
    intro layout p x c e tick
    obtain ⟨v,out,ts,fields,more,obs,h,ran⟩ := c.run e tick
    exact ⟨v,out,_,ran,h.race_free (c.entry e) c.loans⟩
  disclosure := by
    intro layout p x c e tick
    obtain ⟨v,out,ts,fields,more,obs,h,ran⟩ := c.run e tick
    have result := (h.guarantees (c.entry e)).1
    exact ⟨v,out,_,ran,result,fun bad => (result.2.1 bad).2⟩
  effects := by
    intro layout p x c e tick
    obtain ⟨v,out,ts,fields,more,obs,h,ran⟩ := c.run e tick
    exact ⟨v,out,_,ran,h.execution.platform.2.2.2.2⟩
  publicTrace := by
    intro layout p x a b
    exact scheduled_pair a b
  timing := by
    intro layout p x a b ea eb ta tb cost same
    obtain ⟨v,w,out,next,trace,one,two⟩ := scheduled_pair a b ea eb ta tb same
    exact ⟨v,w,out,next,trace,trace,one,two,rfl⟩

end Discv5.RecordBuild.RISCV64

namespace RISCV64.discv5_record_build

open Discv5.RecordBuild.RISCV64 (layout_equal)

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

end RISCV64.discv5_record_build
