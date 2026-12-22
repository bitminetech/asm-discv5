import ImportedProofs.Secp256k1Sign.WhoSearchRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}

variable {other : TranslatedMemory} {memory : Addr → Prop} {d : Runtime other memory}
    {q : Placement} {u v w last : RegisterMachine} {code : Addr → Prop}

def nextTick (i : Input) := if (find i).isSome then 22 else 18

noncomputable def earlyResult (r : Runtime layout ordinary) (i : Input) (n : RegisterMachine) :=
  RecordChange.RISCV64.exitState (decisionState r i n)

structure Ignored (r : Runtime layout ordinary) (p : Placement) (i : Input)
    (m n z last : RegisterMachine) (xs : List RequestFind.RISCV64.Access) : Prop where
  before : Routed r p i m n z xs
  skip : waiting i = none
  steps : r.localRun (nextTick i) z (decisionState r i n) .exit last
  final : Running r last (earlyResult r i n)

theorem Routed.ignore (h : Routed r p i m n z xs) (rights : ExitAccess r) (skip : waiting i = none) :
    ∃ last, Ignored r p i m n z last xs := by
  have gate := h.lookup.gate
  have pc : (decisionState r i n).pc = r.initial.pc + 510 := by
    have next := gate.pc
    rw [skip] at next
    exact next
  obtain ⟨last,run,final⟩ := h.running.finish (nextTick i) pc gate.sp rights
  exact ⟨last,h,skip,run,final⟩

theorem Ignored.result (h : Ignored r p i m n z last xs) (entry : SearchEntry r p i) :
    Correct i code (earlyResult r i n).mem ∧
    RecordChange.RISCV64.WrapperReturnABI r.initial (earlyResult r i n) ∧
    Reseed.RISCV64.NativeEffects r.entered last := by
  obtain ⟨_,correct,abi,_⟩ := h.before.lookup.gate.idle (code := code) h.skip
    h.before.grant.opening.valid h.before.lookup.kept entry.even
  exact ⟨correct,abi,h.final.effects⟩

noncomputable def idleEvents (r : Runtime layout ordinary) (i : Input) (n : RegisterMachine) :=
  prefixEvents r.link i r.initial (returned r n) ++
    [wrapperObservations (decisionState r i n) (block r.link .exit)]

theorem Ignored.same {final} (a : Ignored r p i m n z last xs) (b : Ignored d q k u v w final xs)
    (same : Common r d) (pub : SearchPublic i k) :
    idleEvents r i n = idleEvents d k v := by
  have pc : (decisionState r i n).pc = (decisionState d k v).pc :=
    a.before.lookup.check.same_pc b.before.lookup.check same.pc pub
  have sp : (decisionState r i n).reg 2 = (decisionState d k v).reg 2 :=
    a.before.lookup.gate.sp.trans ((show frameSP r.initial = frameSP d.initial from
      by rw [frameSP,frameSP,same.stack]).trans b.before.lookup.gate.sp.symm)
  have exit := Segment.public .exit d.link pc sp
  simp only [Segment.part] at exit
  rw [idleEvents,idleEvents,a.before.same b.before same pub,same.link,exit]

theorem SearchEntry.ignored_pair (a : SearchEntry r p i) (b : SearchEntry d q k)
    (same : Common r d) (pub : SearchPublic i k) (skip : waiting i = none) :
    ∃ m n z last u v w final xs,
      Ignored r p i m n z last xs ∧ Ignored d q k u v w final xs ∧
      xs.length ≤ 3941 ∧ idleEvents r i n = idleEvents d k v ∧
      Correct i code (earlyResult r i n).mem ∧ Correct k code (earlyResult d k v).mem := by
  obtain ⟨m,n,z,u,v,w,xs,left,right,bound⟩ := a.pair b same pub
  obtain ⟨last,x⟩ := left.ignore a.restore skip
  obtain ⟨final,y⟩ := right.ignore b.restore (pub.waiting_eq.symm.trans skip)
  exact ⟨m,n,z,last,u,v,w,final,xs,x,y,bound,x.same y same pub,
    (x.result a).1,(y.result b).1⟩

end Discv5.OnWhoareyou.RISCV64
