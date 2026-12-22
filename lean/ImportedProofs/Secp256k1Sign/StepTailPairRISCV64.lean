import ImportedProofs.Secp256k1Sign.StepTimerSiteRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {w y z v : CPU} {root actions root' actions' : Word} {Q : Word → Prop} {j : Input}

def TimerPublic (P Q : Word → Prop) (l : LinkLayout) (base root actions root' actions' : Word)
    (i j : Input) (es : List Event) (s w : CPU) :=
  ∀ (a : TimerSite P l base root actions i es s) (d : TimerSite Q l base root' actions' j es w),
    ∃ (place : Bucket.RISCV64.Placement) (pc : Word) (layout : SendMessage.Layout) (arg : Timers.Input)
      (code : Word → Prop) (b b' : Timers.Calls) (alloc : Bool),
      a.setup place pc layout arg code ∧ d.setup place pc layout arg code ∧
      ∃ (c : Timers.RISCV64.Driver place pc layout arg b alloc code a.machine)
        (f : Timers.RISCV64.Driver place pc layout arg b' alloc code d.machine),
        Timers.RISCV64.Boundary c ∧ Timers.RISCV64.Boundary f ∧ Timers.RISCV64.Comparable c f

theorem TimerPublic.pair
    (pub : TimerPublic P Q l base root actions root' actions' i j es s w)
    (a : TimerSite P l base root actions i es s) (d : TimerSite Q l base root' actions' j es w) :
    ∃ t v one two, TimerResult P l base root actions i es s t one ∧
      TimerResult Q l base root' actions' j es w v two ∧ one.events = two.events := by
  obtain ⟨place,pc,layout,arg,code,b,b',alloc,g,k,c,f,h,h',same⟩ := pub a d
  obtain ⟨t,ev,u,run,settle,safe,one⟩ := TimerSite.respond (a := a) g h
  obtain ⟨v,fs,z,run',settle',safe',two⟩ := TimerSite.respond (a := d) k h'
  exact ⟨t,v,_,_,one,two,TimerVisit.Public.trace (.related same)⟩

structure TailPublic (P Q : Word → Prop) (l : LinkLayout) (base root actions root' actions' : Word)
    (i j : Input) (es : List Event) (s w : CPU) : Prop where
  clocks : TimerPublic P Q l base root actions root' actions' i j es s w
  deadlines : ∀ {t v a d y z u k},
    TimerResult P l base root actions i es s t a →
    TimerResult Q l base root' actions' j es w v d →
    WakeVisit.atCall l base root actions i t y u →
    WakeVisit.atCall l base root' actions' j v z k → WakeVisit.Public u k

def TailPair (P Q : Word → Prop) (l : LinkLayout) (base root actions root' actions' : Word)
    (i j : Input) (es : List Event) (s w y z : CPU) :=
  ∃ t v a d u k, TimerResult P l base root actions i es s t a ∧
    TimerResult Q l base root' actions' j es w v d ∧
    WakeVisit.atCall l base root actions i t y u ∧
    WakeVisit.atCall l base root' actions' j v z k ∧
    a.events = d.events ∧ u.events = k.events

theorem TimerResult.finish {a : TimerVisit} (h : TimerResult P l base root actions i es s t a)
    (g : Due P l base root actions i es s) :
    ∃ y u, Finished P l base root actions i es s y ∧
      WakeVisit.atCall l base root actions i t y u := by
  have frame := h.returned
  obtain ⟨y,wake,last,code⟩ := (g.wakeup t h.run).invoke g.text frame.pc h.code
  obtain ⟨u,visit⟩ := wake.visit
  exact ⟨y,u,⟨⟨t,h.run,wake⟩,last.pc,last.stack.trans frame.stack,code,
    frame.kept.trans last.kept⟩,visit⟩

end Discv5.Step.RISCV64
