import ImportedProofs.Secp256k1Sign.StepTimerSiteARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {w y z v : State} {root actions root' actions' : Word} {Q : Word → Prop} {j : Input}

def TimerPublic (P Q : Word → Prop) (l : LinkLayout) (base root actions root' actions' : Word)
    (i j : Input) (es : List Event) (s w : State) :=
  ∀ (a : TimerSite P l base root actions i es s) (d : TimerSite Q l base root' actions' j es w),
    ∃ (layout : SendMessage.Layout) (arg : Timers.Input)
      (code : Word → Prop) (b b' : Timers.Calls) (alloc : Bool),
      a.setup layout arg code ∧ d.setup layout arg code ∧
      ∃ (c : Timers.ARM64.Driver layout arg b alloc code (tailEntry l base false s))
        (f : Timers.ARM64.Driver layout arg b' alloc code (tailEntry l base false w)),
        Timers.ARM64.Boundary c ∧ Timers.ARM64.Boundary f ∧ Timers.ARM64.Comparable c f

theorem TimerPublic.pair
    (pub : TimerPublic P Q l base root actions root' actions' i j es s w)
    (a : TimerSite P l base root actions i es s) (d : TimerSite Q l base root' actions' j es w) :
    ∃ t v one two, TimerResult P l base root actions i es s t one ∧
      TimerResult Q l base root' actions' j es w v two ∧ one.events = two.events := by
  obtain ⟨layout,arg,code,b,b',alloc,g,k,c,f,h,h',same⟩ := pub a d
  obtain ⟨t,ev,u,run,settle,safe,one⟩ := TimerSite.respond (a := a) g h
  obtain ⟨v,fs,z,run',settle',safe',two⟩ := TimerSite.respond (a := d) k h'
  exact ⟨t,v,_,_,one,two,TimerVisit.Public.trace (.related same)⟩

structure TailPublic (P Q : Word → Prop) (l : LinkLayout) (base root actions root' actions' : Word)
    (i j : Input) (es : List Event) (s w : State) : Prop where
  clocks : TimerPublic P Q l base root actions root' actions' i j es s w
  deadlines : ∀ {t v a d y z u k},
    TimerResult P l base root actions i es s t a →
    TimerResult Q l base root' actions' j es w v d →
    WakeVisit.atCall l base root actions i t y u →
    WakeVisit.atCall l base root' actions' j v z k → WakeVisit.Public u k

def TailPair (P Q : Word → Prop) (l : LinkLayout) (base root actions root' actions' : Word)
    (i j : Input) (es : List Event) (s w y z : State) :=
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
  obtain ⟨y,wake,last,code⟩ := (g.wakeup t h.run).invoke g.text frame.pc h.code frame.live
  obtain ⟨u,visit⟩ := wake.visit
  exact ⟨y,u,⟨⟨t,h.run,wake⟩,last.pc,last.stack.trans frame.stack,last.live,code,
    frame.kept.trans last.kept⟩,visit⟩

end Discv5.Step.ARM64
