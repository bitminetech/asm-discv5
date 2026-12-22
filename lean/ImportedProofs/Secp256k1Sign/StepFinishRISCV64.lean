import ImportedProofs.Secp256k1Sign.StepWakeRunRISCV64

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
variable {root actions : Word}

def TimerStage (l : LinkLayout) (base root actions : Word) (i : Input) (es : List Event)
    (s t : CPU) : Prop :=
  ∃ (h : BranchSite (placed s)) (m : RegisterMachine),
  TailJump l base false s h m ∧ Timed l base root actions (Discv5.Step.start i es) s h m t

def TimerGrant (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (es : List Event) (s : CPU) : Prop :=
  Sail.BitVec.access (base + relative l (tailEdge false)) 0 = 0#1 ∧
  ∃ h : BranchSite (placed s), ∀ m, TailJump l base false s h m →
    TimerAccess P l base root actions (Discv5.Step.start i es) s h m ∧
    (∀ t, Timed l base root actions (Discv5.Step.start i es) s h m t → Active l base t)

theorem TimerGrant.invoke (g : TimerGrant P l base root actions i es s)
    (text : RecordBuild.Change.covers P base (bytes l).length)
    (pc : s.pc = base + BitVec.ofNat 64 (beforeTail false))
    (code : Installed l base s) :
    ∃ t, TimerStage l base root actions i es s t ∧ TailFrame P base false s t ∧
      Installed l base t := by
  obtain ⟨aligned,h,provide⟩ := g
  obtain ⟨m,jump⟩ := tail_jump pc code h aligned
  obtain ⟨grant,active⟩ := provide m jump
  obtain ⟨t,run,frame⟩ := grant.run jump
  exact ⟨t,⟨h,m,jump,run⟩,frame,frame.loaded text code (active t run)⟩

def WakeStage (l : LinkLayout) (base root actions : Word) (i : Input)
    (s t : CPU) : Prop :=
  ∃ (h : BranchSite (placed s)) (m : RegisterMachine),
  TailJump l base true s h m ∧ Woke l base root actions i s h m t

def WakeGrant (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (s : CPU) : Prop :=
  Sail.BitVec.access (base + relative l (tailEdge true)) 0 = 0#1 ∧
  ∃ h : BranchSite (placed s), ∀ m, TailJump l base true s h m →
    WakeAccess P l base root actions i s h m ∧
    (∀ t, Woke l base root actions i s h m t → Active l base t)

theorem WakeGrant.invoke (g : WakeGrant P l base root actions i s)
    (text : RecordBuild.Change.covers P base (bytes l).length)
    (pc : s.pc = base + BitVec.ofNat 64 (beforeTail true))
    (code : Installed l base s) :
    ∃ t, WakeStage l base root actions i s t ∧ TailFrame P base true s t ∧
      Installed l base t := by
  obtain ⟨aligned,h,provide⟩ := g
  obtain ⟨m,jump⟩ := tail_jump pc code h aligned
  obtain ⟨grant,active⟩ := provide m jump
  obtain ⟨t,run,frame⟩ := grant.run jump
  exact ⟨t,⟨h,m,jump,run⟩,frame,frame.loaded text code (active t run)⟩

structure Due (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (es : List Event) (s : CPU) : Prop where
  text : RecordBuild.Change.covers P base (bytes l).length
  timers : TimerGrant P l base root actions i es s
  wakeup : ∀ t, TimerStage l base root actions i es s t → WakeGrant P l base root actions i t

structure Finished (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (es : List Event) (s t : CPU) : Prop where
  order : ∃ u, TimerStage l base root actions i es s u ∧ WakeStage l base root actions i u t
  pc : t.pc = base+528
  stack : t.reg 2 = s.reg 2
  code : Installed l base t
  stable : Stable P s t

theorem AtTimers.finish (h : AtTimers P l base s t i es)
    (g : Due P l base (s.reg 9) (s.reg 21) i es t) :
    ∃ v, Finished P l base (s.reg 9) (s.reg 21) i es t v := by
  obtain ⟨u,timer,frame,loaded⟩ := g.timers.invoke g.text h.pc h.code
  obtain ⟨v,wake,last,code⟩ := (g.wakeup u timer).invoke g.text frame.pc loaded
  exact ⟨v,⟨u,timer,wake⟩,last.pc,last.stack.trans frame.stack,code,frame.kept.trans last.kept⟩

end Discv5.Step.RISCV64
