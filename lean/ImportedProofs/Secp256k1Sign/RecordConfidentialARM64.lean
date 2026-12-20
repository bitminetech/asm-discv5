import ImportedProofs.Secp256k1Sign.RecordObservedARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire

variable {l : LinkLayout} {link : HashLink} {scope scope' : BorrowScope} {a b : Authority}
  {i j s t u v : State} {x : Input} {sk sk' : Vector UInt8 32} {fpcr fpcr' : BitVec 32}
  {e : FrontEvents} {c : Nested false .linux (target l i.pc .sign)}
  {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat}

theorem Resources.observed (one : Resources l link scope a i x sk) (two : Resources l link scope' b j x sk')
    (fpcr fpcr' : BitVec 32) (left : BorrowEnvironment scope (fun _ => True))
    (right : BorrowEnvironment scope' (fun _ => True)) (k k' : Nat) (same : Public i j x sk sk') :
    ∃ out out' seqBytes fields more more' obs,
      Observed l link a fpcr i x sk left k out seqBytes fields more obs ∧
      Observed l link b fpcr' j x sk' right k' out' seqBytes fields more' obs ∧
      more.map observeMore = more'.map observeMore ∧
      decodedEvents leave out = decodedEvents leave out' := by
  by_cases small : (payload x).length ≤ 233
  · obtain ⟨s,t,u,v,e,c,front⟩ := one.front fpcr small
    obtain ⟨s',t',u',v',e',d,front'⟩ := two.front fpcr' small
    have ev := front.public front' same.base same.ptr same.sp
    subst e'
    obtain ⟨r,r',events,ran,ran',read,read',ret,ret',rc⟩ :=
      pair_across same.base same.ptr front.signer front'.signer left right (k+e.ticks) (k'+e.ticks)
        (first := c.cpu) (second := d.cpu) rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) same.work
        (congrArg Prod.fst same.release)
    obtain ⟨out,tail,done,wrote,exit⟩ := front.signer.returned ran read front.retained one.sign.grant
      one.afterCall one.before.separate one.before.restore
    obtain ⟨out',tail',done',wrote',exit'⟩ := front'.signer.returned ran' read' front'.retained two.sign.grant
      two.afterCall two.before.separate two.before.restore
    obtain ⟨start,opening⟩ := front.payloadRun.opening
    obtain ⟨start',opening'⟩ := front'.payloadRun.opening
    have openEq := opening.public opening' one.before two.before one.room.toSpace two.room.toSpace same
    subst start'
    have calls := front.sites_public front' same
    have results := done
    have moved := ret
    rw [same.base,same.ptr] at moved
    obtain ⟨branches,status⟩ := moved.public ret' same.work rc
    rw [same.base,same.ptr,same.work] at results
    obtain ⟨storage,seen,seen'⟩ := results.closing done' status same.release
    have closeEq := results.public done' status same.release
    rw [← same.base,← same.ptr,← same.work] at seen
    refine ⟨out,out',_,_,_,some (e,events,decodedEvents (statusOps (r'.readReg64 .x0)) r',tail'),_,.signed front rfl (fun _ _ => rfl) ran ret done opening seen wrote exit,
      ?_,?_,
      exit.public exit' same.base same.sp same.back⟩
    · rw [calls]
      exact .signed front' rfl (fun _ _ => rfl) ran' ret' done' opening' seen' wrote' exit'
    · simp only [Option.map_some,observeMore,branches,closeEq]
  · have long := Nat.lt_of_not_ge small
    obtain ⟨out,seqBytes,fields,first,exit⟩ := one.decline long
    obtain ⟨out',seqBytes',fields',first',exit'⟩ := two.decline long
    obtain ⟨seqEq,roundEq⟩ := first.public first' same.base same.ptr same.sp
    subst seqBytes' fields'
    obtain ⟨start,opening⟩ := first.opening
    obtain ⟨start',opening'⟩ := first'.opening
    have openEq := opening.public opening' one.before two.before one.room.toSpace two.room.toSpace same
    subst start'
    exact ⟨out,out',seqBytes,fields,none,none,_,.decline long first opening exit,
      .decline long first' opening' exit',rfl,
      exit.public exit' same.base same.sp same.back⟩

end Discv5.RecordBuild.ARM64
