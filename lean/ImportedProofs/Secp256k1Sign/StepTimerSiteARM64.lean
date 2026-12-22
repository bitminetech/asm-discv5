import ImportedProofs.Secp256k1Sign.StepQueuePairARM64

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

open Timers.ARM64 (settled race_free)

variable {root actions : Word}

structure TimerSite (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (es : List Event) (s : State) where
  jump : TailJump l base false s
  reload : ∀ t, Timed l base root actions (Discv5.Step.start i es) s t →
    TailFrame P base false s t → (image l base).CodeLoaded t.mem

theorem TimerGrant.site (g : TimerGrant P l base root actions i es s)
    (text : Protects P l base)
    (pc : s.pc = base + BitVec.ofNat 64 (beforeTail false))
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running) :
    Nonempty (TimerSite P l base root actions i es s) := by
  obtain ⟨_,active⟩ := g
  have jump := tail_jump pc code live
  exact ⟨⟨jump,fun t run frame => frame.loaded text code (active t run)⟩⟩

variable {a : TimerSite P l base root actions i es s}

def TimerSite.setup (_a : TimerSite P l base root actions i es s)
    (d : SendMessage.Layout) (arg : Timers.Input) (code : Word → Prop) :=
  d.state = root ∧ d.actions.base = actions ∧ s.readReg64 (.gpr 22) = d.scratch.base ∧
    arg.now = (Discv5.Step.start i es).now ∧
    (∀ q, P q → code q)

structure TimerResult (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (es : List Event) (s t : State) (v : TimerVisit) : Prop where
  run : TimerStage l base root actions i es s t
  returned : TailFrame P base false s t
  code : (image l base).CodeLoaded t.mem
  visit : TimerVisit.atCall l base root actions i es s t v

theorem TimerSite.respond {d : SendMessage.Layout} {arg : Timers.Input} {code : Word → Prop}
    {b : Timers.Calls} {alloc : Bool}
    {c : Timers.ARM64.Driver d arg b alloc code (tailEntry l base false s)}
    (access : a.setup d arg code) (permit : Timers.ARM64.Boundary c) :
    ∃ t events out, ∃ (run : Timers.ARM64.Execution c events out)
        (ok : Timers.ARM64.Settlement c events out) (safe : Timers.ARM64.RaceFree c events out),
      TimerResult P l base root actions i es s t
        ⟨d,arg,b,alloc,code,_,c,permit,events,out,run,ok,safe⟩ := by
  obtain ⟨node,queue,scratch,time,retain⟩ := access
  obtain ⟨events,out,run⟩ := permit.env.complete.1
  have ok := settled permit run
  have safe := race_free permit run
  have ret := (permit.env.complete.2 _ _ run).2.1.1
  have ops : (Timers.route arg alloc).filterMap (Timers.Op.action arg) =
      (Discv5.Step.start i es).timers arg alloc := by
    simpa [Discv5.Step.Start.timers,← time] using ok.order
  let final := out
  have timed : Timed l base root actions (Discv5.Step.start i es) s final :=
    ⟨d,arg,b,alloc,code,node,queue,scratch,time,c,permit,events,out,run,ok,safe,ops,rfl⟩
  have frame : TailFrame P base false s final := by
    unfold final
    refine a.jump.entry.returned ret.pc ret.sp (ret.saved 22 (by decide) (by decide)) ret.running ?_
    intro q hq
    exact safe.text _ (retain q hq)
  exact ⟨final,events,out,run,ok,safe,⟨a.jump,timed⟩,frame,a.reload _ timed frame,
    node,queue,scratch,time,ops,a.jump,rfl,rfl⟩

end Discv5.Step.ARM64
