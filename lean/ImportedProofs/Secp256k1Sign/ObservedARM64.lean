import ImportedProofs.Secp256k1Sign.PublicSuffixARM64

namespace Discv5.IDSign.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Authority)
open Discv5.Imported.Secp256k1Sign.Supplier (status)

set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

variable {layout : LinkLayout} {s t : State} {a b : Authority}

structure Separation (layout : LinkLayout) (s : State) : Prop where
  callee : ¬ (prefixScope layout s).protected (signAddress s.pc layout)
  continuation : ¬ (callScope layout s).protected (s.readReg64 .lr)

theorem Execution.first {env : Peers layout s} {tick before middle after actual out final}
    (h : Execution layout s a env tick before middle after actual out final)
    (apart : Separation layout s) :
    ∀ e ∈ before ++ middle ++ after, e.pc ≠ s.readReg64 .lr :=
  fun e he found => apart.continuation (found ▸ (h.access e he).1 _ (.inl ⟨0, by decide, by simp⟩))

theorem Entered.same_prefix {env : Peers layout s} {other : Peers layout t}
    {k j fpcr fpcr' before before' prior prior' actual actual' c d}
    (one : Entered layout s a fpcr env k before prior actual c)
    (two : Entered layout t b fpcr' other j before' prior' actual' d)
    (l : Resources layout s a) (r : Resources layout t b)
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
theorem Resources.public (l : Resources layout s a) (r : Resources layout t b)
    (first second : BitVec 32) (left : Peers layout s) (right : Peers layout t)
    (k j : Nat) (sep : Separation layout s) (sep' : Separation layout t)
    (same : PublicGeometry s t) (release : status (reference (inputs s)) = status (reference (inputs t))) :
    ∃ before middle after child₁ child₂ out₁ out₂ final₁ final₂,
      Execution layout s a left k before middle after child₁ out₁ final₁ ∧
      Execution layout t b right j before middle after child₂ out₂ final₂ ∧
      Returned s final₁ (out₁.readReg64 .x0) ∧ Returned t final₂ (out₂.readReg64 .x0) ∧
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
  obtain ⟨after₁,final₁,path₁,ret₁,tail₁⟩ := one.finish_serial l ra
  obtain ⟨after₂,final₂,path₂,ret₂,tail₂⟩ := two.finish_serial r rb
  have frame₁ := ra.frame (one.call.saved_frame l.entry one.hash)
    (one.hash.site l.entry one.call.dispatches).visible
  have frame₂ := rb.frame (two.call.saved_frame r.entry two.hash)
    (two.hash.site r.entry two.call.dispatches).visible
  have pc₁ := ra.2.1.pc.trans one.call.dispatches.link
  have pc₂ := rb.2.1.pc.trans two.call.dispatches.link
  have exitEq := exit_public same frame₁ frame₂
    (pc₁.trans ((congrArg (· + 0x8c#64) same.pc).trans pc₂.symm)) eq
  have end₁ := (ra.returned one.call l.entry one.hash).pc
  have end₂ := (rb.returned two.call r.entry two.hash).pc
  have raw₁ := ra.exit_trace one.call l.entry one.hash l.apart
  have raw₂ := rb.exit_trace two.call r.entry two.hash r.apart
  have a := first_prefix tail₁ end₁ (fun e he => path₁.first sep e (List.mem_append_right _ he)) raw₁ end₁
  have b := first_prefix tail₂ end₂ (fun e he => path₂.first sep' e (List.mem_append_right _ he)) raw₂ end₂
  have afterEq : after₁ = after₂ := by rw [a,b,exitEq,same.link]
  rw [← afterEq] at path₂
  exact ⟨before₁,middle,after₁,child₁,child₂,out₁,out₂,final₁,final₂,path₁,path₂,ret₁,ret₂,eq⟩

end Discv5.IDSign.ARM64
