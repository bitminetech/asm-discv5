import ImportedProofs.Secp256k1Sign.StepTimerHostARM64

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

open Timers.ARM64

variable {root actions : Word} {first : Discv5.Step.Start}

def TimerAccess (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (first : Discv5.Step.Start) (s : State) : Prop :=
  ∃ (d : SendMessage.Layout) (i : Timers.Input) (b : Timers.Calls) (alloc : Bool)
    (code : Word → Prop), d.state = root ∧ d.actions.base = actions ∧
    s.readReg64 (.gpr 22) = d.scratch.base ∧ i.now = first.now ∧
    ∃ c : Driver d i b alloc code (tailEntry l base false s),
      (∀ q, P q → code q) ∧
      StepHost d i b alloc code (tailEntry l base false s) ∧
      (Timers.ARM64.Start d i b alloc code (tailEntry l base false s) → Boundary c)

def Timed (l : LinkLayout) (base root actions : Word)
    (first : Discv5.Step.Start) (s : State) (t : State) : Prop :=
  ∃ (d : SendMessage.Layout) (i : Timers.Input) (b : Timers.Calls) (alloc : Bool)
    (code : Word → Prop), d.state = root ∧ d.actions.base = actions ∧
    s.readReg64 (.gpr 22) = d.scratch.base ∧ i.now = first.now ∧
    ∃ c : Driver d i b alloc code (tailEntry l base false s),
      Boundary c ∧ ∃ events out, Execution c events out ∧
        Settlement c events out ∧ RaceFree c events out ∧
        (Timers.route i alloc).filterMap (Timers.Op.action i) = first.timers i alloc ∧
        t = out

theorem TimerAccess.run (g : TimerAccess P l base root actions first s)
    (jump : TailJump l base false s) :
    ∃ t, Timed l base root actions first s t ∧ TailFrame P base false s t := by
  obtain ⟨d,i,b,alloc,code,node,queue,scratch,time,c,retain,host,grants⟩ := g
  have permit := grants (host.start jump.entry scratch)
  obtain ⟨events,out,run⟩ := permit.env.complete.1
  have ok := settled permit run
  have safe := race_free permit run
  have ret := (permit.env.complete.2 _ _ run).2.1.1
  refine ⟨out,⟨d,i,b,alloc,code,node,queue,scratch,time,c,permit,
    events,out,run,ok,safe,?_,rfl⟩,?_⟩
  · simpa [Discv5.Step.Start.timers,← time] using ok.order
  · refine jump.entry.returned ret.pc ret.sp (ret.saved 22 (by decide) (by decide)) ret.running ?_
    intro q hq
    exact safe.text _ (retain q hq)

end Discv5.Step.ARM64
