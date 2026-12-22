import ImportedProofs.Secp256k1Sign.StepKeyFrameX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

/-- Registers needed by the commit and the caller's protected bytes. -/
structure ScanFrame (P : Word → Prop) (s t : Cpu) : Prop where
  stack : t.regs.rsp = s.regs.rsp
  node : t.regs.rbx = s.regs.rbx
  tick : t.regs.rbp = s.regs.rbp
  events : t.regs.r12 = s.regs.r12
  scratch : t.regs.r13 = s.regs.r13
  actions : t.regs.r14 = s.regs.r14
  direction : t.flags.df = s.flags.df
  live : t.ms = none
  memory : ∀ a, P a → t.mem.read a = s.mem.read a

variable {P : Word → Prop} {s t u : Cpu} {base : Word}

theorem ScanFrame.trans (f : ScanFrame P s t) (g : ScanFrame P t u) : ScanFrame P s u :=
  ⟨g.stack.trans f.stack,
    g.node.trans f.node,
    g.tick.trans f.tick,
    g.events.trans f.events,
    g.scratch.trans f.scratch,
    g.actions.trans f.actions,
    g.direction.trans f.direction,
    g.live,
    fun a ha => (g.memory a ha).trans (f.memory a ha)⟩

theorem Frame.scan_frame (f : Frame s t) (P : Word → Prop) : ScanFrame P s t := by
  refine ⟨f.stack,
    f.node,
    f.tick,
    f.events,
    f.scratch,
    f.actions,
    f.direction,
    f.live,
    fun a _ => ?_⟩
  rw [f.memory]

theorem Advanced.scan_frame (f : Advanced s t base) (P : Word → Prop)
    (sep : ∀ a, P a → ∀ i < 8, a ≠ s.regs.rsp+8+BitVec.ofNat 64 i) :
    ScanFrame P s t := by
  refine ⟨?_,?_,?_,?_,?_,?_,f.direction,f.live,fun a h => f.outside a (sep a h)⟩ <;>
    rw [f.args] <;> rfl

theorem ScanFrame.actions_eq (h : ScanFrame P s t)
    (protect : ∀ i < 8, P (s.regs.r14 + BitVec.ofNat 64 i)) : actionSize t = actionSize s := by
  rw [actionSize,actionSize,h.actions]
  exact same_word _ _ _ (fun i hi => h.memory _ (protect i hi))

end Discv5.Step.X86_64
