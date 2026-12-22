import ImportedProofs.Secp256k1Sign.StepQueuePairRISCV64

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

open LeanRV64D
open Discv5.Reseed.RISCV64 (projectedMemory projected_read)
open Discv5.RecordChange.RISCV64 (projection)
open Timers.RISCV64 (settled race_free)

variable {root actions : Word}

structure TimerSite (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (es : List Event) (s : CPU) where
  branch : BranchSite (placed s)
  machine : RegisterMachine
  jump : TailJump l base false s branch machine
  reload : ∀ t, Timed l base root actions (Discv5.Step.start i es) s branch machine t →
    TailFrame P base false s t → Installed l base t

theorem TimerGrant.site (g : TimerGrant P l base root actions i es s)
    (text : RecordBuild.Change.covers P base (bytes l).length)
    (pc : s.pc = base + BitVec.ofNat 64 (beforeTail false))
    (code : Installed l base s) :
    Nonempty (TimerSite P l base root actions i es s) := by
  obtain ⟨aligned,h,provide⟩ := g
  obtain ⟨m,jump⟩ := tail_jump pc code h aligned
  obtain ⟨_,active⟩ := provide m jump
  exact ⟨⟨h,m,jump,fun t run frame => frame.loaded text code (active t run)⟩⟩

variable {a : TimerSite P l base root actions i es s}

def TimerSite.setup (a : TimerSite P l base root actions i es s)
    (place : Bucket.RISCV64.Placement) (pc : Word) (d : SendMessage.Layout) (arg : Timers.Input) (code : Word → Prop) :=
  d.state = root ∧ d.actions.base = actions ∧ s.reg 20 = d.scratch.base ∧
    arg.now = (Discv5.Step.start i es).now ∧
    pc = (tailEntry l base false s).pc ∧
    (∀ q, P q → a.branch.layout.observed q → a.branch.layout.backing q = place.physical q) ∧
    (∀ q, P q → code q)

structure TimerResult (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (es : List Event) (s t : CPU) (v : TimerVisit) : Prop where
  run : TimerStage l base root actions i es s t
  returned : TailFrame P base false s t
  code : Installed l base t
  visit : TimerVisit.atCall l base root actions i es s t v

theorem TimerSite.respond {d : SendMessage.Layout} {arg : Timers.Input} {code : Word → Prop}
    {place : Bucket.RISCV64.Placement} {pc : Word} {b : Timers.Calls} {alloc : Bool}
    {c : Timers.RISCV64.Driver place pc d arg b alloc code a.machine}
    (access : a.setup place pc d arg code) (permit : Timers.RISCV64.Boundary c) :
    ∃ t events out, ∃ (run : Timers.RISCV64.Execution c events out)
        (ok : Timers.RISCV64.Settlement c events out) (safe : Timers.RISCV64.RaceFree c events out),
      TimerResult P l base root actions i es s t
        ⟨place,pc,d,arg,b,alloc,code,_,c,permit,events,out,run,ok,safe⟩ := by
  obtain ⟨node,queue,scratch,time,rfl,mapping,retain⟩ := access
  obtain ⟨events,out,run⟩ := permit.env.complete.1
  have ok := settled permit run
  have safe := race_free permit run
  have ret := (permit.env.complete.2 _ _ run).2.1.1
  have ops : (Timers.route arg alloc).filterMap (Timers.Op.action arg) =
      (Discv5.Step.start i es).timers arg alloc := by
    simpa [Discv5.Step.Start.timers,← time] using ok.order
  let final := projection a.branch.layout out (tailEntry l base false s)
  have timed : Timed l base root actions (Discv5.Step.start i es) s a.branch a.machine final :=
    ⟨d,arg,b,alloc,code,node,queue,scratch,time,place,c,permit,events,out,run,ok,safe,ops,rfl⟩
  have frame : TailFrame P base false s final := by
    unfold final
    refine a.jump.entry.returned a.jump.view ret.pc ret.sp ret.saved ?_
    intro q hq
    change (projectedMemory a.branch.layout out (tailEntry l base false s).mem).read8 q = _
    by_cases seen : a.branch.layout.observed q
    · rw [projected_read seen,← a.jump.view.ram q seen,mapping q hq seen]
      exact safe.text _ (retain q hq)
    · classical
      simp [projectedMemory,Arm64.Memory.read8,seen]
  exact ⟨final,events,out,run,ok,safe,⟨a.branch,a.machine,a.jump,timed⟩,frame,a.reload _ timed frame,
    node,queue,scratch,time,ops,rfl,a.branch,a.jump,rfl⟩

end Discv5.Step.RISCV64
