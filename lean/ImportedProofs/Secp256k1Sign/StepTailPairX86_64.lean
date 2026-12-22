import ImportedProofs.Secp256k1Sign.StepTimerSiteX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {w y z v : Cpu} {root actions root' actions' : Word} {Q : Word → Prop} {j : Input}

def TimerPublic (P Q : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions root' actions' : Word)
    (i j : Input) (es : List Event) (s w : Cpu) :=
  ∀ (a : TimerSite P l A base root actions i es s) (d : TimerSite Q l A base root' actions' j es w),
    ∃ (layout : SendMessage.Layout) (arg : Timers.Input)
      (code : Word → Prop) (auth : MsgFinish.X86_64.Authority) (b b' : Timers.Calls) (alloc : Bool),
      a.setup layout arg code ∧ d.setup layout arg code ∧
      ∃ (c : Timers.X86_64.Driver layout arg b alloc code (tailEntry l base false s))
        (f : Timers.X86_64.Driver layout arg b' alloc code (tailEntry l base false w)),
        Timers.X86_64.Boundary auth c ∧ Timers.X86_64.Boundary auth f ∧ Timers.X86_64.Comparable c f

theorem TimerPublic.pair
    (pub : TimerPublic P Q l A base root actions root' actions' i j es s w)
    (a : TimerSite P l A base root actions i es s) (d : TimerSite Q l A base root' actions' j es w) :
    ∃ t v one two, TimerResult P l A base root actions i es s t one ∧
      TimerResult Q l A base root' actions' j es w v two ∧ one.events = two.events := by
  obtain ⟨layout,arg,code,auth,b,b',alloc,g,k,c,f,h,h',same⟩ := pub a d
  obtain ⟨t,ev,u,run,settle,safe,one⟩ := TimerSite.respond (a := a) g h
  obtain ⟨v,fs,z,run',settle',safe',two⟩ := TimerSite.respond (a := d) k h'
  exact ⟨t,v,_,_,one,two,TimerVisit.Public.trace (.related same)⟩

structure TailPublic (P Q : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions root' actions' : Word)
    (i j : Input) (es : List Event) (s w : Cpu) : Prop where
  clocks : TimerPublic P Q l A base root actions root' actions' i j es s w
  deadlines : ∀ {t v a d y z u k},
    TimerResult P l A base root actions i es s t a →
    TimerResult Q l A base root' actions' j es w v d →
    WakeVisit.atCall l A base root actions i t y u →
    WakeVisit.atCall l A base root' actions' j v z k → WakeVisit.Public u k

def TailPair (P Q : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions root' actions' : Word)
    (i j : Input) (es : List Event) (s w y z : Cpu) :=
  ∃ t v a d u k, TimerResult P l A base root actions i es s t a ∧
    TimerResult Q l A base root' actions' j es w v d ∧
    WakeVisit.atCall l A base root actions i t y u ∧
    WakeVisit.atCall l A base root' actions' j v z k ∧
    a.events = d.events ∧ u.events = k.events

theorem TimerResult.finish {a : TimerVisit} (h : TimerResult P l A base root actions i es s t a)
    (g : Due P l A base root actions i es s) :
    ∃ y u, Finished P l A base root actions i es s y ∧
      WakeVisit.atCall l A base root actions i t y u := by
  have frame := h.returned
  obtain ⟨y,wake,last,code⟩ := (g.wakeup t h.run).invoke g.text frame.pc h.code frame.live
  obtain ⟨u,visit⟩ := wake.visit
  exact ⟨y,u,⟨⟨t,h.run,wake⟩,last.pc,last.stack.trans frame.stack,last.live,code,
    frame.kept.trans last.kept⟩,visit⟩

end Discv5.Step.X86_64
