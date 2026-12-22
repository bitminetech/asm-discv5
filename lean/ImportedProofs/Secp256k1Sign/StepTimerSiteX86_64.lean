import ImportedProofs.Secp256k1Sign.StepQueuePairX86_64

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

open Timers.X86_64 (settled race_free)

variable {root actions : Word}

structure TimerSite (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions : Word)
    (i : Input) (es : List Event) (s : Cpu) where
  jump : TailJump l A base false s
  reload : ∀ t, Timed l base root actions (Discv5.Step.start i es) s t →
    TailFrame P base false s t → Installed l A.executable base t

theorem TimerGrant.site (g : TimerGrant P l A base root actions i es s)
    (text : RecordBuild.Change.covers P base (bytes l).length)
    (pc : s.rip = base + BitVec.ofNat 64 (beforeTail false))
    (code : Installed l A.executable base s) (live : s.ms = none) :
    Nonempty (TimerSite P l A base root actions i es s) := by
  obtain ⟨ready,_⟩ := g
  have jump := tail_jump pc code live ready
  exact ⟨⟨jump,fun _ _ frame => frame.loaded text code⟩⟩

variable {a : TimerSite P l A base root actions i es s}

def TimerSite.setup (_a : TimerSite P l A base root actions i es s)
    (d : SendMessage.Layout) (arg : Timers.Input) (code : Word → Prop) :=
  d.state = root ∧ d.actions.base = actions ∧ s.regs.r13 = d.scratch.base ∧
    arg.now = (Discv5.Step.start i es).now ∧
    (∀ q, P q → ∀ k < 8, q ≠ s.regs.rsp-8 + BitVec.ofNat 64 k) ∧
    (∀ q, P q → code q)

structure TimerResult (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions : Word)
    (i : Input) (es : List Event) (s t : Cpu) (v : TimerVisit) : Prop where
  run : TimerStage l A base root actions i es s t
  returned : TailFrame P base false s t
  code : Installed l A.executable base t
  visit : TimerVisit.atCall l A base root actions i es s t v

theorem TimerSite.respond {d : SendMessage.Layout} {arg : Timers.Input} {code : Word → Prop}
    {auth : MsgFinish.X86_64.Authority} {b : Timers.Calls} {alloc : Bool}
    {c : Timers.X86_64.Driver d arg b alloc code (tailEntry l base false s)}
    (access : a.setup d arg code) (permit : Timers.X86_64.Boundary auth c) :
    ∃ t events out, ∃ (run : Timers.X86_64.Execution c events out)
        (ok : Timers.X86_64.Settlement auth c events out) (safe : Timers.X86_64.RaceFree auth c events out),
      TimerResult P l A base root actions i es s t
        ⟨d,arg,b,alloc,code,_,auth,c,permit,events,out,run,ok,safe⟩ := by
  obtain ⟨node,queue,scratch,time,off,retain⟩ := access
  obtain ⟨events,out,run⟩ := permit.env.complete.1
  have ok := settled permit run
  have safe := race_free permit run
  have ret := (permit.env.complete.2 _ _ run).2.1.1
  have ops : (Timers.route arg alloc).filterMap (Timers.Op.action arg) =
      (Discv5.Step.start i es).timers arg alloc := by
    simpa [Discv5.Step.Start.timers,← time] using ok.order
  let final := out
  have timed : Timed l base root actions (Discv5.Step.start i es) s final :=
    ⟨d,arg,b,alloc,code,node,queue,scratch,time,auth,c,permit,events,out,run,ok,safe,ops,rfl⟩
  have frame : TailFrame P base false s final := by
    unfold final
    refine a.jump.entry.returned ret.pc ret.sp ret.saved.2.2.2.1 ret.running off ?_
    intro q hq
    have eq := safe.text _ (retain q hq)
    rwa [Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read] at eq
  exact ⟨final,events,out,run,ok,safe,⟨a.jump,timed⟩,frame,a.reload _ timed frame,
    node,queue,scratch,time,ops,a.jump,rfl,rfl⟩

end Discv5.Step.X86_64
