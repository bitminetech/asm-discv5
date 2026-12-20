import ImportedProofs.Secp256k1Sign.RecordObservedRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.RISCV64 (linkedText)
open Discv5.IDSign.RISCV64 (Nested SignText)
attribute [local irreducible] reference signature wire

variable {sk sk' : Vector UInt8 32} {scope scope' : BorrowScope} {authority : Authority}
  {schedule : MemorySchedule scope.protected} {other : MemorySchedule scope'.protected}
  {c : Nested (linkedAddress l + relative l .sign)}

variable {i j : CPU} {right : RegisterMachine} {auth' : Authority}

theorem Resources.observed (one : Resources layout p l i entered x sk schedule authority)
    (two : Resources layout p l j right x sk' other auth')
    (first second : Policy layout p) (k k' : Nat) (same : Public i j x sk sk') :
    ∃ v v' out out' seqBytes fields more more' obs,
      Observed layout p l i entered x sk schedule first k v out seqBytes fields more obs ∧
      Observed layout p l j right x sk' other second k' v' out' seqBytes fields more' obs ∧
      more.map observeMore = more'.map observeMore ∧
      wrapperObservations v (exitBlock l) = wrapperObservations v' (exitBlock l) := by
  by_cases small : (payload x).length ≤ 233
  · obtain ⟨e,r,s,child,c,front⟩ := one.front first k small
    obtain ⟨e',r',s',child',d,front'⟩ := two.front second k' small
    have ev := front.public front' same.ptr same.sp
    subst e'
    have work : workPtr i = workPtr j := by rw [workPtr,workPtr,frameSP,frameSP,same.sp]
    have b := front'.signer
    rw [← same.ptr] at b
    obtain ⟨m,m',t,t',events,ret,ret',rc⟩ :=
      front.signer.pair b first second (e.signTick l k r) (e.signTick l k' r') work
        (congrArg Prod.fst same.release)
    obtain ⟨_,status,result⟩ := ret.public ret' rc
    rw [same.ptr] at ret'
    obtain ⟨v,out,tail,done⟩ := ret.finish one.before
    obtain ⟨v',out',tail',done'⟩ := ret'.finish two.before
    obtain ⟨endEq,exitEq⟩ := done.public done' same result
    obtain ⟨m₁,a₁,b₁,n₁,u₁,t₁,v₁,w₁,z₁,f₁,earlier,contentRun,go,ready,hashed,call⟩ := front.ran
    obtain ⟨m₂,a₂,b₂,n₂,u₂,t₂,v₂,w₂,z₂,f₂,earlier',contentRun',go',ready',hashed',call'⟩ := front'.ran
    obtain ⟨open₁,opening⟩ := earlier.run.opening
    obtain ⟨open₂,opening'⟩ := earlier'.run.opening
    have openEq := opening.public opening' one.before two.before same
    subst open₂
    have initialSites : InitialSites layout p l i entered x sk first k e r s child open₁
        (frontSites l a₁ t₁ r s) :=
      ⟨_,_,_,_,_,_,_,_,_,_,earlier,contentRun,go,ready,hashed,call,opening,rfl⟩
    have initialSites' : InitialSites layout p l j right x sk' second k' e r' s' child' open₁
        (frontSites l a₂ t₂ r' s') :=
      ⟨_,_,_,_,_,_,_,_,_,_,earlier',contentRun',go',ready',hashed',call',opening',rfl⟩
    rw [same.ptr,work] at contentRun
    have calls := contentRun.sites_public contentRun' (hashed.pc.trans hashed'.pc.symm)
    obtain ⟨last,ran,exit⟩ := done.ran
    obtain ⟨last',ran',exit'⟩ := done'.ran
    rw [same.ptr,work] at ran
    obtain ⟨storage,seen,seen'⟩ := ran.closing ran' result same.release
    rw [← same.ptr,← work] at seen
    refine ⟨v,v',out,out',e.sequenceBytes,e.fields,_,some (e,events,wrapperObservations t' (statusSites l (t'.reg 10)),tail'),_,.signed front ret done initialSites
      ⟨last,seen,exit⟩,?_,?_,exitEq⟩
    · rw [calls]
      exact .signed front' ret' done' initialSites' ⟨last',seen',exit'⟩
    · simp only [Option.map_some,observeMore,status,endEq]
  · have long := Nat.lt_of_not_ge small
    obtain ⟨m,v,z,trace,fields,out,a,exit⟩ := one.decline first k long
    obtain ⟨m',v',z',trace',fields',out',b,exit'⟩ := two.decline second k' long
    obtain ⟨eq,eq'⟩ := a.run.public b.run same.ptr same.sp
    subst trace' fields'
    obtain ⟨start,opening⟩ := a.run.opening
    obtain ⟨start',opening'⟩ := b.run.opening
    have openEq := opening.public opening' one.before two.before same
    subst start'
    exact ⟨v,v',out,out',trace,fields,none,none,_,.decline long a opening exit,
      .decline long b opening' exit',rfl,exit.public exit' same.sp⟩

end Discv5.RecordBuild.RISCV64
