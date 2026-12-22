import ImportedProofs.Secp256k1Sign.StepTimerHostRISCV64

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

open Timers.RISCV64
open LeanRV64D
open Discv5.Reseed.RISCV64 (projectedMemory projected_read)
open Discv5.RecordChange.RISCV64 (projection)

variable {root actions : Word} {first : Discv5.Step.Start} {h : BranchSite (placed s)} {m : RegisterMachine}

def TimerAccess (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (first : Discv5.Step.Start) (s : CPU) (h : BranchSite (placed s)) (m : RegisterMachine) : Prop :=
  ∃ (d : SendMessage.Layout) (i : Timers.Input) (b : Timers.Calls) (alloc : Bool)
    (code : Word → Prop), d.state = root ∧ d.actions.base = actions ∧
    s.reg 20 = d.scratch.base ∧ i.now = first.now ∧
    ∃ p : Bucket.RISCV64.Placement,
    ∃ c : Driver p (tailEntry l base false s).pc d i b alloc code m,
      (∀ q, P q → code q) ∧
      (∀ q, P q → h.layout.observed q → h.layout.backing q = p.physical q) ∧
      StepHost p (tailEntry l base false s).pc d i b alloc code m ∧
      (Timers.RISCV64.Start p (tailEntry l base false s).pc d i b alloc code m → Boundary c)

def Timed (l : LinkLayout) (base root actions : Word)
    (first : Discv5.Step.Start) (s : CPU) (h : BranchSite (placed s)) (m : RegisterMachine) (t : CPU) : Prop :=
  ∃ (d : SendMessage.Layout) (i : Timers.Input) (b : Timers.Calls) (alloc : Bool)
    (code : Word → Prop), d.state = root ∧ d.actions.base = actions ∧
    s.reg 20 = d.scratch.base ∧ i.now = first.now ∧
    ∃ p : Bucket.RISCV64.Placement,
    ∃ c : Driver p (tailEntry l base false s).pc d i b alloc code m,
      Boundary c ∧ ∃ events out, Execution c events out ∧
        Settlement c events out ∧ RaceFree c events out ∧
        (Timers.route i alloc).filterMap (Timers.Op.action i) = first.timers i alloc ∧
        t = projection h.layout out (tailEntry l base false s)

theorem TimerAccess.run (g : TimerAccess P l base root actions first s h m)
    (jump : TailJump l base false s h m) :
    ∃ t, Timed l base root actions first s h m t ∧ TailFrame P base false s t := by
  obtain ⟨d,i,b,alloc,code,node,queue,scratch,time,p,c,retain,mapping,host,grants⟩ := g
  have permit := grants (host.start jump.view jump.entry scratch)
  obtain ⟨events,out,run⟩ := permit.env.complete.1
  have ok := settled permit run
  have safe := race_free permit run
  have ret := (permit.env.complete.2 _ _ run).2.1.1
  refine ⟨projection h.layout out (tailEntry l base false s),⟨d,i,b,alloc,code,node,queue,scratch,time,p,c,permit,
    events,out,run,ok,safe,?_,rfl⟩,?_⟩
  · simpa [Discv5.Step.Start.timers,← time] using ok.order
  · refine jump.entry.returned jump.view ret.pc ret.sp ret.saved ?_
    intro q hq
    change (projectedMemory h.layout out (tailEntry l base false s).mem).read8 q = _
    by_cases seen : h.layout.observed q
    · rw [projected_read seen,← jump.view.ram q seen,mapping q hq seen]
      exact safe.text _ (retain q hq)
    · classical
      simp [projectedMemory,Arm64.Memory.read8,seen]

end Discv5.Step.RISCV64
