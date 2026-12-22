import ImportedProofs.Secp256k1Sign.StepWakeRunARM64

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

variable {root actions : Word}

def TimerStage (l : LinkLayout) (base root actions : Word) (i : Input) (es : List Event)
    (s t : State) : Prop :=
  TailJump l base false s ∧ Timed l base root actions (Discv5.Step.start i es) s t

def TimerGrant (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (es : List Event) (s : State) : Prop :=
  TimerAccess P l base root actions (Discv5.Step.start i es) s ∧
    (∀ t, Timed l base root actions (Discv5.Step.start i es) s t → Active l base s t)

theorem TimerGrant.invoke (g : TimerGrant P l base root actions i es s)
    (text : Protects P l base)
    (pc : s.pc = base + BitVec.ofNat 64 (beforeTail false))
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ t, TimerStage l base root actions i es s t ∧ TailFrame P base false s t ∧
      (image l base).CodeLoaded t.mem := by
  obtain ⟨grant,active⟩ := g
  have jump := tail_jump pc code live
  obtain ⟨t,run,frame⟩ := grant.run jump
  exact ⟨t,⟨jump,run⟩,frame,frame.loaded text code (active t run)⟩

def WakeStage (l : LinkLayout) (base root actions : Word) (i : Input)
    (s t : State) : Prop :=
  TailJump l base true s ∧ Woke l base root actions i s t

def WakeGrant (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (s : State) : Prop :=
  WakeAccess P l base root actions i s ∧
    (∀ t, Woke l base root actions i s t → Active l base s t)

theorem WakeGrant.invoke (g : WakeGrant P l base root actions i s)
    (text : Protects P l base)
    (pc : s.pc = base + BitVec.ofNat 64 (beforeTail true))
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ t, WakeStage l base root actions i s t ∧ TailFrame P base true s t ∧
      (image l base).CodeLoaded t.mem := by
  obtain ⟨grant,active⟩ := g
  have jump := tail_jump pc code live
  obtain ⟨t,run,frame⟩ := grant.run jump
  exact ⟨t,⟨jump,run⟩,frame,frame.loaded text code (active t run)⟩

structure Due (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (es : List Event) (s : State) : Prop where
  text : Protects P l base
  timers : TimerGrant P l base root actions i es s
  wakeup : ∀ t, TimerStage l base root actions i es s t → WakeGrant P l base root actions i t

structure Finished (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (es : List Event) (s t : State) : Prop where
  order : ∃ u, TimerStage l base root actions i es s u ∧ WakeStage l base root actions i u t
  pc : t.pc = base+676
  stack : t.sp = s.sp
  live : t.status = .Running
  code : (image l base).CodeLoaded t.mem
  stable : Stable P s t

theorem AtTimers.finish (h : AtTimers P l base s t i es)
    (g : Due P l base (s.readReg64 .x19) (s.readReg64 (.gpr 23)) i es t) :
    ∃ v, Finished P l base (s.readReg64 .x19) (s.readReg64 (.gpr 23)) i es t v := by
  obtain ⟨u,timer,frame,loaded⟩ := g.timers.invoke g.text h.pc h.code h.live
  obtain ⟨v,wake,last,code⟩ := (g.wakeup u timer).invoke g.text frame.pc loaded frame.live
  exact ⟨v,⟨u,timer,wake⟩,last.pc,last.stack.trans frame.stack,last.live,code,frame.kept.trans last.kept⟩

end Discv5.Step.ARM64
