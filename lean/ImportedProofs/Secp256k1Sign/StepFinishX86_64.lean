import ImportedProofs.Secp256k1Sign.StepWakeRunX86_64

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

variable {root actions : Word}

def TimerStage (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions : Word) (i : Input) (es : List Event)
    (s t : Cpu) : Prop :=
  TailJump l A base false s ∧ Timed l base root actions (Discv5.Step.start i es) s t

def TimerGrant (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions : Word)
    (i : Input) (es : List Event) (s : Cpu) : Prop :=
  TailAccess A l base false s ∧
  TimerAccess P l base root actions (Discv5.Step.start i es) s

theorem TimerGrant.invoke (g : TimerGrant P l A base root actions i es s)
    (text : RecordBuild.Change.covers P base (bytes l).length)
    (pc : s.rip = base + BitVec.ofNat 64 (beforeTail false))
    (code : Installed l A.executable base s) (live : s.ms = none) :
    ∃ t, TimerStage l A base root actions i es s t ∧ TailFrame P base false s t ∧
      Installed l A.executable base t := by
  obtain ⟨ready,grant⟩ := g
  have jump := tail_jump pc code live ready
  obtain ⟨t,run,frame⟩ := grant.run jump
  exact ⟨t,⟨jump,run⟩,frame,frame.loaded text code⟩

def WakeStage (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions : Word) (i : Input)
    (s t : Cpu) : Prop :=
  TailJump l A base true s ∧ Woke l base root actions i s t

def WakeGrant (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions : Word)
    (i : Input) (s : Cpu) : Prop :=
  TailAccess A l base true s ∧
  WakeAccess P l base root actions i s

theorem WakeGrant.invoke (g : WakeGrant P l A base root actions i s)
    (text : RecordBuild.Change.covers P base (bytes l).length)
    (pc : s.rip = base + BitVec.ofNat 64 (beforeTail true))
    (code : Installed l A.executable base s) (live : s.ms = none) :
    ∃ t, WakeStage l A base root actions i s t ∧ TailFrame P base true s t ∧
      Installed l A.executable base t := by
  obtain ⟨ready,grant⟩ := g
  have jump := tail_jump pc code live ready
  obtain ⟨t,run,frame⟩ := grant.run jump
  exact ⟨t,⟨jump,run⟩,frame,frame.loaded text code⟩

structure Due (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions : Word)
    (i : Input) (es : List Event) (s : Cpu) : Prop where
  text : RecordBuild.Change.covers P base (bytes l).length
  timers : TimerGrant P l A base root actions i es s
  wakeup : ∀ t, TimerStage l A base root actions i es s t → WakeGrant P l A base root actions i t

structure Finished (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions : Word)
    (i : Input) (es : List Event) (s t : Cpu) : Prop where
  order : ∃ u, TimerStage l A base root actions i es s u ∧ WakeStage l A base root actions i u t
  pc : t.rip = base+708
  stack : t.regs.rsp = s.regs.rsp
  live : t.ms = none
  code : Installed l A.executable base t
  stable : Stable P s t

theorem AtTimers.finish (h : AtTimers P l A base s t i es)
    (g : Due P l A base (s.regs.rbx) (s.regs.r14) i es t) :
    ∃ v, Finished P l A base (s.regs.rbx) (s.regs.r14) i es t v := by
  obtain ⟨u,timer,frame,loaded⟩ := g.timers.invoke g.text h.pc h.code h.live
  obtain ⟨v,wake,last,code⟩ := (g.wakeup u timer).invoke g.text frame.pc loaded frame.live
  exact ⟨v,⟨u,timer,wake⟩,last.pc,last.stack.trans frame.stack,last.live,code,frame.kept.trans last.kept⟩

end Discv5.Step.X86_64
