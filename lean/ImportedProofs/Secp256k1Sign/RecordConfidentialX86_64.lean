import ImportedProofs.Secp256k1Sign.RecordObservedX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire

variable {l : LinkLayout} {link : HashLink} {scope scope' : BorrowScope} {a b : Authority}
  {i j s t u v : Cpu} {x : Input} {sk sk' : Vector UInt8 32}
  {e : FrontEvents} {c : Nested false .linux (childPC l i.rip .sign)}
  {env : Environment scope} {tick : Nat}

theorem Resources.observed (one : Resources l link scope a i x sk) (two : Resources l link scope' b j x sk')
    (left : Environment scope)
    (right : Environment scope') (k k' : Nat) (same : Public i j x sk sk') :
    ∃ out out' seqBytes fields more more' obs,
      Observed l link a i x sk left k out seqBytes fields more obs ∧
      Observed l link b j x sk' right k' out' seqBytes fields more' obs ∧
      more.map observeMore = more'.map observeMore ∧
      parentTrace leave out = parentTrace leave out' := by
  by_cases small : (payload x).length ≤ 233
  · obtain ⟨s,t,u,v,e,c,front⟩ := one.front small
    obtain ⟨s',t',u',v',e',d,front'⟩ := two.front small
    have ev := front.public front' same.base same.ptr same.sp
    subst e'
    obtain ⟨r,r',events,ran,ran',ret,ret',rc⟩ :=
      pair_across same.base same.ptr front.signer front'.signer left right (k+e.ticks) (k'+e.ticks)
        same.work
        (congrArg Prod.fst same.release)
    obtain ⟨out,tail,done,wrote,exit⟩ := front.signer.returned ran one.rights front.retained front.forward
      one.afterCall one.before.separate one.before.running one.before.returnOK
    obtain ⟨out',tail',done',wrote',exit'⟩ := front'.signer.returned ran' two.rights front'.retained front'.forward
      two.afterCall two.before.separate two.before.running two.before.returnOK
    obtain ⟨start,opening⟩ := front.payloadRun.opening
    obtain ⟨start',opening'⟩ := front'.payloadRun.opening
    have openEq := opening.public opening' one.before two.before same
    subst start'
    have calls := front.sites_public front' same
    have results := done
    have moved := ret
    rw [same.base,same.ptr] at moved
    obtain ⟨branches,status⟩ := moved.public ret' rc
    rw [same.base,same.ptr,same.work] at results
    obtain ⟨storage,seen,seen'⟩ := results.closing done' two.before.exit status same.release
    have closeEq := results.public done' two.before.exit status same.release
    rw [← same.base,← same.ptr,← same.work] at seen
    refine ⟨out,out',_,_,_,some (e,events,parentTrace (statusOps (r'.regs.rax)) r',tail'),_,.signed front ran ret done opening seen wrote exit,
      ?_,?_,
      exit.public exit' same.base same.sp⟩
    · rw [calls]
      exact .signed front' ran' ret' done' opening' seen' wrote' exit'
    · simp only [Option.map_some,observeMore,branches,closeEq]
  · have long := Nat.lt_of_not_ge small
    obtain ⟨out,seqBytes,fields,first,exit⟩ := one.decline long
    obtain ⟨out',seqBytes',fields',first',exit'⟩ := two.decline long
    obtain ⟨seqEq,roundEq⟩ := first.public first' same.base same.ptr same.sp
    subst seqBytes' fields'
    obtain ⟨start,opening⟩ := first.opening
    obtain ⟨start',opening'⟩ := first'.opening
    have openEq := opening.public opening' one.before two.before same
    subst start'
    exact ⟨out,out',seqBytes,fields,none,none,_,.decline long first opening exit,
      .decline long first' opening' exit',rfl,
      exit.public exit' same.base same.sp⟩

end Discv5.RecordBuild.X86_64
