import Requirements.Discv5IDSignARM64

namespace Discv5.IDSign.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (CallAccess borrow_accesses_race_free)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

variable {layout : LinkLayout}

theorem Invocation.run (c : Invocation layout) (env : c.Environment) (tick : Nat) :
    ∃ out trace rc, c.Scheduled env tick trace out ∧ Returned c.cpu out rc ∧
      PreservedCaller layout c.cpu out ∧ trace.length ≤ budget layout c.cpu ∧
      ∀ e ∈ trace, CallAccess (callScope layout c.cpu) (observedAccessEvent e) := by
  obtain ⟨before,middle,after,actual,child,out,path,done,kept⟩ :=
    c.resources.complete c.fpcr env tick
  exact ⟨out,before ++ middle ++ after,child.readReg64 .x0,
    ⟨⟨before,middle,after,actual,child,path,rfl⟩,done.pc,path.first c.separation⟩,
    done,kept,path.bound,path.access⟩

theorem Invocation.public (a b : Invocation layout) (ea : a.Environment) (eb : b.Environment)
    (ta tb : Nat) (same : a.Public b) :
    ∃ outA outB trace, a.Scheduled ea ta trace outA ∧ b.Scheduled eb tb trace outB := by
  obtain ⟨before,middle,after,x,y,u,v,outA,outB,left,right,one,two,_⟩ :=
    a.resources.public b.resources a.fpcr b.fpcr ea eb ta tb a.separation b.separation same.1 same.2
  exact ⟨outA,outB,before ++ middle ++ after,
    ⟨⟨before,middle,after,x,u,left,rfl⟩,one.pc,left.first a.separation⟩,
    ⟨⟨before,middle,after,y,v,right,rfl⟩,two.pc,right.first b.separation⟩⟩

theorem layout_equal (linked : LinkLayout) : Discv5.Baseline.Equal (layoutRequirements linked) where
  reference := by
    intro c env tick
    obtain ⟨out,trace,_,ran,result,_,_,_⟩ := c.run env tick
    exact ⟨out,trace,ran,result.result,result.output.failure,result.output.success⟩
  abi := by
    intro c env tick
    obtain ⟨out,trace,_,ran,result,kept,_,_⟩ := c.run env tick
    exact ⟨out,trace,ran,result.stack,result.saved,kept.platform⟩
  memorySafety := by
    intro c env tick
    obtain ⟨out,trace,_,ran,_,kept,_,grants⟩ := c.run env tick
    exact ⟨out,trace,ran,grants,fun p hit => kept.outside p (.inl hit) (c.disjoint p hit)⟩
  termination := by
    intro c env tick
    obtain ⟨out,trace,_,ran,result,_,bound,_⟩ := c.run env tick
    exact ⟨out,trace,ran,bound,result.live⟩
  concurrency := by
    intro c env tick
    obtain ⟨out,trace,_,ran,_,_,_,grants⟩ := c.run env tick
    exact ⟨out,trace,ran,fun e found step cpu =>
      borrow_accesses_race_free _ _ _ (grants e found) (env.accesses step cpu trivial)⟩
  publicTrace := Invocation.public
  disclosure := by
    intro c env tick
    obtain ⟨out,trace,_,ran,result,_,_,_⟩ := c.run env tick
    refine ⟨out,trace,ran,⟨result.output.failure,result.output.success⟩,?_⟩
    intro failed
    apply result.output.failure
    rw [result.result] at failed
    cases answer : reference (inputs c.cpu) with
    | error => rfl
    | ok => rw [answer] at failed; exact (failed rfl).elim
  timing := by
    intro a b ea eb ta tb _ same
    obtain ⟨outA,outB,trace,first,second⟩ := a.public b ea eb ta tb same
    exact ⟨outA,outB,trace,trace,first,second,rfl⟩
  effects := by
    intro c env tick
    obtain ⟨out,trace,_,ran,_,_,_,grants⟩ := c.run env tick
    exact ⟨out,trace,ran,fun e found => (grants e found).2.2⟩

end Discv5.IDSign.ARM64

namespace ARM64.discv5_id_sign

open Discv5.IDSign.ARM64 (layout_equal)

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

end ARM64.discv5_id_sign
