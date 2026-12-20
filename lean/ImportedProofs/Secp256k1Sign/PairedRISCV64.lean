import ImportedProofs.Secp256k1Sign.ExecutionRISCV64

namespace Discv5.IDSign.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform SamePermission KeepsEager
  NativeEffects applyPeer PeerLocalPath VirtualState)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 5500000
set_option maxRecDepth 34000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    {entered m previous final : RegisterMachine} {s domain challenge ephemeral before prior : CPU}
    {scope : BorrowScope}


open Discv5.Copy.RISCV64 (Placement)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
open Discv5.Reseed.RISCV64 (nativeObservation)
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

variable {layoutB : TranslatedMemory} {ordinaryB : Addr → Prop}
    {envB : Nat → Option (PeerWrite layoutB ordinaryB)} {tickB : Nat}
    {enteredB mB previousB finalB : RegisterMachine} {t domainB challengeB ephemeralB beforeB priorB : CPU}
    {scopeB : BorrowScope}


variable {p q : Placement} {schedule : MemorySchedule scope.protected} {scheduleB : MemorySchedule scopeB.protected}

theorem Start.pair
    (a : Start layout ordinary linked env tick entered s scope)
    (b : Start layoutB ordinaryB linked envB tickB enteredB t scopeB)
    (same : PublicInput s t) (release : status (reference (inputs s)) = status (reference (inputs t)))
    (schedule : MemorySchedule scope.protected) (scheduleB : MemorySchedule scopeB.protected) :
    ∃ u v events, Scheduled a.c schedule (signBodyTick linked a.before tick) events u ∧
      Scheduled b.c scheduleB (signBodyTick linked b.before tickB) events v ∧ u.reg 10 = v.reg 10 := by
  have h₁ := a.issued.call.dispatches
  have h₂ := b.issued.call.dispatches
  have x := a.issued.site
  have y := b.issued.site
  have sp : a.prior.reg 2 = b.prior.reg 2 := by
    rw [← h₁.2.1, ← h₂.2.1, x.sp,y.sp,same.stack]
  have key : a.prior.reg 9 = b.prior.reg 9 := by
    rw [← h₁.2.2.1,← h₂.2.2.1,x.key,y.key,same.keyAddress]
  have dst : a.prior.reg 22 = b.prior.reg 22 := by
    rw [← h₁.2.2.2.2.1,← h₂.2.2.2.2.1,x.destination,y.destination,same.resultAddress]
  obtain ⟨u,v,events,left,right,_,_,raw⟩ :=
    launch_pair a.issued.call b.issued.call a.issued.loan b.issued.loan
      (signBodyTick linked a.before tick) (signBodyTick linked b.before tickB)
      schedule scheduleB sp key dst release
  exact ⟨u,v,events,left,right,raw⟩

theorem Resources.public (left : Resources layout ordinary p entered linked s scope)
    (right : Resources layoutB ordinaryB q enteredB linked t scopeB)
    (env : Nat → Option (PeerWrite layout ordinary)) (envB : Nat → Option (PeerWrite layoutB ordinaryB))
    (tick tickB : Nat)
    (rights : ∀ n u, SamePermission u (u.write (schedule.advance n u)))
    (rightsB : ∀ n u, SamePermission u (u.write (scheduleB.advance n u)))
    (same : PublicInput s t) (release : status (reference (inputs s)) = status (reference (inputs t))) :
    ∃ trace cost done doneB after afterB,
      Execution layout ordinary linked env tick entered s schedule trace cost done after ∧
      Execution layoutB ordinaryB linked envB tickB enteredB t scheduleB trace cost doneB afterB := by
  obtain ⟨a⟩ := left.start env tick
  obtain ⟨b⟩ := right.start envB tickB
  obtain ⟨early,fst,snd,clock⟩ := a.pre.public b.pre same
  obtain ⟨u,v,events,runA,runB,raw⟩ := a.pair b same release schedule scheduleB
  obtain ⟨done,fin⟩ := a.finish left rights runA
  obtain ⟨doneB,finB⟩ := b.finish right rightsB runB
  have sp : u.reg 2 = v.reg 2 := by rw [fin.sp,finB.sp,frameSP,frameSP,same.stack]
  have route : u.reg 10 = 4 ↔ v.reg 10 = 4 := by rw [raw]
  have tail := tail_observations linked (linkedAddress linked) u v fin.pc finB.pc sp route fin.grants finB.grants
  have args := argument_observations .sign linked a.prior b.prior (a.pre.hash.pc.trans b.pre.hash.pc.symm)
  refine ⟨_,_,done,doneB,_,_,⟨a,early,events,u,fst,fin,rfl,rfl,rfl⟩,
    ⟨b,early,events,v,snd,finB,?_,?_,rfl⟩⟩
  · simp only [report,args,tail]
  · unfold steps TailBlock
    change u.reg 10#5 = v.reg 10#5 at raw
    rw [clock,raw]

end Discv5.IDSign.RISCV64
