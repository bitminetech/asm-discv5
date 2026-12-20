import ImportedProofs.Secp256k1Sign.RecordPathRISCV64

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

theorem Resources.paired (one : Resources layout p l i entered x sk schedule authority)
    (two : Resources layout p l j right x sk' other auth')
    (first second : Policy layout p) (k k' : Nat) (same : Public i j x sk sk') :
    ∃ v v' out out' seqBytes fields more more',
      Execution layout p l i entered x sk schedule first k v out seqBytes fields more ∧
      Execution layout p l j right x sk' other second k' v' out' seqBytes fields more' ∧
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
    refine ⟨v,v',out,out',e.sequenceBytes,e.fields,_,_,.signed front ret done,
      .signed front' ret' done',?_,exitEq⟩
    simp only [Option.map_some,observeMore,status,endEq]
  · have long := Nat.lt_of_not_ge small
    obtain ⟨m,v,z,trace,fields,out,a,exit⟩ := one.decline first k long
    obtain ⟨m',v',z',trace',fields',out',b,exit'⟩ := two.decline second k' long
    obtain ⟨eq,eq'⟩ := a.run.public b.run same.ptr same.sp
    subst trace' fields'
    exact ⟨v,v',out,out',trace,fields,none,none,.decline long a exit,
      .decline long b exit',rfl,exit.public exit' same.sp⟩

theorem Resources.run (h : Resources layout p l i entered x sk schedule authority)
    (plan : Policy layout p) (tick : Nat) :
    ∃ v out seqBytes fields more,
      Execution layout p l i entered x sk schedule plan tick v out seqBytes fields more ∧
      VirtualState layout out (exitState v) ∧ WrapperReturnABI i (exitState v) ∧
      EndResult i.mem (exitState v).mem (statePtr i) ((exitState v).reg 10) x sk := by
  obtain ⟨v,_,out,_,seqBytes,fields,more,_,run,_,_,_⟩ :=
    h.paired h plan plan tick tick ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨_,_,exit⟩ := run.exit_path
  exact ⟨v,out,seqBytes,fields,more,run,exit.ready.view,exit.abi,exit.result⟩

end Discv5.RecordBuild.RISCV64
