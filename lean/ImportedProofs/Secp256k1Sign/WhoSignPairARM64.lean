import ImportedProofs.Secp256k1Sign.WhoSignExitARM64

namespace Discv5.IDSign.ARM64.Embedded
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Imported.Secp256k1Sign.Supplier (status)

set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

variable {layout : LinkLayout} {s t : State} {a b : Authority}

variable {g f : BorrowScope}

theorem Opened.same_prefix {env : BorrowEnvironment g (fun _ => True)} {other : BorrowEnvironment f (fun _ => True)}
    {k j fpcr fpcr' before before' prior prior' actual actual' c d}
    (one : Opened layout s a fpcr env k before prior actual c)
    (two : Opened layout t b fpcr' other j before' prior' actual' d)
    (l : Host layout s a g) (r : Host layout t b f)
    (sep : Separation layout s) (sep' : Separation layout t) (same : PublicGeometry s t) :
    before = before' := by
  obtain ⟨events,_,_,raw,raw',endA,endB⟩ := public_prefix l.entry r.entry l.digest r.digest same
  have a := first_prefix (link := signAddress s.pc layout) one.serial one.call.dispatches.pc
    (fun e he found => sep.callee (found ▸ (one.safe e he).1 _ (.inl ⟨0, by decide, by simp⟩))) raw endA
  have b := first_prefix (link := signAddress t.pc layout) two.serial two.call.dispatches.pc
    (fun e he found => sep'.callee (found ▸ (two.safe e he).1 _ (.inl ⟨0, by decide, by simp⟩))) raw' endB
  exact a.trans ((congrArg (fun addr => events.takeWhile (fun e => e.pc != addr))
    (congrArg (fun pc => signAddress pc layout) same.pc)).trans b.symm)

/-- The two executions share every retired instruction observation, including
    the invalid-key branch. The two peer schedules and secrets may differ. -/
theorem Host.pair (l : Host layout s a g) (r : Host layout t b f)
    (first second : BitVec 32) (left : BorrowEnvironment g (fun _ => True)) (right : BorrowEnvironment f (fun _ => True))
    (k j : Nat) (sep : Separation layout s) (sep' : Separation layout t)
    (same : PublicGeometry s t) (release : status (reference (inputs s)) = status (reference (inputs t))) :
    ∃ before middle after child₁ child₂ out₁ out₂ final₁ final₂,
      Run layout s a left k before middle after child₁ out₁ final₁ ∧
      Run layout t b right j before middle after child₂ out₂ final₂ ∧
      Returned s final₁ (out₁.readReg64 .x0) ∧ Returned t final₂ (out₂.readReg64 .x0) ∧
      (∀ q, g.protected q → ¬(callScope layout s).exclusive q → final₁.mem.cells q = s.mem.cells q) ∧
      (∀ q, f.protected q → ¬(callScope layout t).exclusive q → final₂.mem.cells q = t.mem.cells q) ∧
      out₁.readReg64 .x0 = out₂.readReg64 .x0 := by
  obtain ⟨before₁,prior₁,child₁,c,one⟩ := l.enter first left k
  obtain ⟨before₂,prior₂,child₂,d,two⟩ := r.enter second right j
  have beforeEq := one.same_prefix two l r sep sep' same
  subst before₂
  obtain ⟨out₁,out₂,middle,ra,rb,eq⟩ := shared_schedule one.call two.call one.loan two.loan
    (k + before₁.length) (j + before₁.length) left right one.cpu one.memory two.cpu two.memory
    same.pc (by rw [same.pc]) (by rw [one.hash.sp, two.hash.sp, same.stack])
    (by rw [one.hash.key, two.hash.key, same.key])
    (by rw [one.hash.output, two.hash.output, same.output]) release
  obtain ⟨after₁,final₁,path₁,ret₁,keep₁,grants₁,tail₁⟩ := one.finish l ra
  obtain ⟨after₂,final₂,path₂,ret₂,keep₂,grants₂,tail₂⟩ := two.finish r rb
  have frame₁ := ra.frame (one.call.saved_frame l.entry one.hash)
    (visible l.embed (one.hash.site l.entry one.call.dispatches))
  have frame₂ := rb.frame (two.call.saved_frame r.entry two.hash)
    (visible r.embed (two.hash.site r.entry two.call.dispatches))
  have pc₁ := ra.2.1.pc.trans one.call.dispatches.link
  have pc₂ := rb.2.1.pc.trans two.call.dispatches.link
  have exitEq := exit_public same frame₁ frame₂
    (pc₁.trans ((congrArg (· + 0x8c#64) same.pc).trans pc₂.symm)) eq
  have end₁ := (returned ra l.embed one.call l.entry one.hash).pc
  have end₂ := (returned rb r.embed two.call r.entry two.hash).pc
  have raw₁ := exit_trace ra l.embed one.call l.entry one.hash l.apart
  have raw₂ := exit_trace rb r.embed two.call r.entry two.hash r.apart
  have a := first_prefix tail₁ end₁ (fun e he => fun found =>
    sep.continuation (found ▸ (grants₁ e he).1 _ (.inl ⟨0, by decide, by simp⟩))) raw₁ end₁
  have b := first_prefix tail₂ end₂ (fun e he => fun found =>
    sep'.continuation (found ▸ (grants₂ e he).1 _ (.inl ⟨0, by decide, by simp⟩))) raw₂ end₂
  have afterEq : after₁ = after₂ := by rw [a,b,exitEq,same.link]
  rw [← afterEq] at path₂
  exact ⟨before₁,middle,after₁,child₁,child₂,out₁,out₂,final₁,final₂,path₁,path₂,ret₁,ret₂,keep₁,keep₂,eq⟩

end Discv5.IDSign.ARM64.Embedded
