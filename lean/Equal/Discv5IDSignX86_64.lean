import Requirements.Discv5IDSignX86_64

namespace Discv5.IDSign.X86_64

open X86
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.Baseline (borrow_accesses_race_free)
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

variable {layout : LinkLayout} {base : Val}

theorem Invocation.public (a b : Invocation layout base) (ea : a.Environment) (eb : b.Environment)
    (ta tb : Nat) (same : a.Public b) :
    ∃ outA outB trace, a.Scheduled ea ta trace outA ∧ b.Scheduled eb tb trace outB := by
  obtain ⟨trace,x,y,left,right,p,_,q,_⟩ := a.resources.public b.resources ea eb ta tb same.1 same.2
  exact ⟨x,y,trace,⟨left,p.pc,left.first a.continuation⟩,right,q.pc,right.first b.continuation⟩

theorem Invocation.run (c : Invocation layout base) (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Scheduled env tick trace out ∧ Post c.outer c.cpu out ∧
      stablePlatform out = stablePlatform c.cpu := by
  obtain ⟨trace,x,_,left,_,post,abi,_⟩ := c.resources.public c.resources env env tick tick
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
  exact ⟨x,trace,⟨left,post.pc,left.first c.continuation⟩,post,abi⟩

theorem layout_equal (linked : LinkLayout) : Discv5.Baseline.Equal (layoutRequirements linked) where
  reference := by
    intro base c env tick
    obtain ⟨out,trace,ran,result,_⟩ := c.run env tick
    exact ⟨out,trace,ran,result.code,result.failure,result.success⟩
  abi := by
    intro base c env tick
    obtain ⟨out,trace,ran,result,abi⟩ := c.run env tick
    exact ⟨out,trace,ran,result.stackPointer,result.registers,abi⟩
  memorySafety := by
    intro base c env tick
    obtain ⟨out,trace,ran,result,_⟩ := c.run env tick
    exact ⟨out,trace,ran,ran.1.access,fun p seen off => result.frame p seen
      (fun h => off (c.privateArea p (.inl h))) (fun h => off (c.privateArea p (.inr h)))⟩
  termination := by
    intro base c env tick
    obtain ⟨out,trace,ran,result,_⟩ := c.run env tick
    exact ⟨out,trace,ran,ran.1.bounded,result.live⟩
  concurrency := by
    intro base c env tick
    obtain ⟨out,trace,ran,_,_⟩ := c.run env tick
    exact ⟨out,trace,ran,fun e found step cpu =>
      borrow_accesses_race_free _ _ _ (ran.1.access e found) (env.permitted step cpu)⟩
  publicTrace := fun _ => Invocation.public
  disclosure := by
    intro base c env tick
    obtain ⟨out,trace,ran,result,_⟩ := c.run env tick
    refine ⟨out,trace,ran,⟨result.failure,result.success⟩,?_⟩
    intro failed
    apply result.failure
    rw [result.code] at failed
    cases answer : reference (inputs c.cpu) with
    | error => rfl
    | ok => rw [answer] at failed; exact (failed rfl).elim
  timing := by
    intro base a b ea eb ta tb _ same
    obtain ⟨outA,outB,trace,first,second⟩ := a.public b ea eb ta tb same
    exact ⟨outA,outB,trace,trace,first,second,rfl⟩
  effects := by
    intro base c env tick
    obtain ⟨out,trace,ran,_,_⟩ := c.run env tick
    exact ⟨out,trace,ran,fun e found => (ran.1.access e found).2.2⟩

end Discv5.IDSign.X86_64

namespace X86_64.discv5_id_sign

open Discv5.IDSign.X86_64 (layout_equal)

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

end X86_64.discv5_id_sign
