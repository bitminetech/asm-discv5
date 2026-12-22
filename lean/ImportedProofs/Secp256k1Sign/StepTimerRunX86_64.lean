import ImportedProofs.Secp256k1Sign.StepTimerHostX86_64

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

open Timers.X86_64

variable {root actions : Word} {first : Discv5.Step.Start}

def TimerAccess (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (first : Discv5.Step.Start) (s : Cpu) : Prop :=
  ∃ (d : SendMessage.Layout) (i : Timers.Input) (b : Timers.Calls) (alloc : Bool)
    (code : Word → Prop), d.state = root ∧ d.actions.base = actions ∧
    s.regs.r13 = d.scratch.base ∧ i.now = first.now ∧
    ∃ auth : MsgFinish.X86_64.Authority,
    ∃ c : Driver d i b alloc code (tailEntry l base false s),
      (∀ q, P q → code q) ∧
      (∀ q, P q → ∀ k < 8, q ≠ s.regs.rsp-8 + BitVec.ofNat 64 k) ∧
      StepHost d i b alloc code (tailEntry l base false s) ∧
      (Timers.X86_64.Start d i b alloc code (tailEntry l base false s) → Boundary auth c)

def Timed (l : LinkLayout) (base root actions : Word)
    (first : Discv5.Step.Start) (s : Cpu) (t : Cpu) : Prop :=
  ∃ (d : SendMessage.Layout) (i : Timers.Input) (b : Timers.Calls) (alloc : Bool)
    (code : Word → Prop), d.state = root ∧ d.actions.base = actions ∧
    s.regs.r13 = d.scratch.base ∧ i.now = first.now ∧
    ∃ auth : MsgFinish.X86_64.Authority,
    ∃ c : Driver d i b alloc code (tailEntry l base false s),
      Boundary auth c ∧ ∃ events out, Execution c events out ∧
        Settlement auth c events out ∧ RaceFree auth c events out ∧
        (Timers.route i alloc).filterMap (Timers.Op.action i) = first.timers i alloc ∧
        t = out

theorem TimerAccess.run (g : TimerAccess P l base root actions first s)
    (jump : TailJump l A base false s) :
    ∃ t, Timed l base root actions first s t ∧ TailFrame P base false s t := by
  obtain ⟨d,i,b,alloc,code,node,queue,scratch,time,auth,c,retain,off,host,grants⟩ := g
  have permit := grants (host.start jump.entry scratch)
  obtain ⟨events,out,run⟩ := permit.env.complete.1
  have ok := settled permit run
  have safe := race_free permit run
  have ret := (permit.env.complete.2 _ _ run).2.1.1
  refine ⟨out,⟨d,i,b,alloc,code,node,queue,scratch,time,auth,c,permit,
    events,out,run,ok,safe,?_,rfl⟩,?_⟩
  · simpa [Discv5.Step.Start.timers,← time] using ok.order
  · refine jump.entry.returned ret.pc ret.sp ret.saved.2.2.2.1 ret.running off ?_
    intro q hq
    have eq := safe.text _ (retain q hq)
    rwa [Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read] at eq

end Discv5.Step.X86_64
