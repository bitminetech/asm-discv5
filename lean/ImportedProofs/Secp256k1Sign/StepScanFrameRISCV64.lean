import ImportedProofs.Secp256k1Sign.StepRetainRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

/-- Registers needed by the commit and the caller's protected bytes. -/
structure ScanFrame (P : Word → Prop) (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2
  node : t.reg 9 = s.reg 9
  tick : t.reg 18 = s.reg 18
  events : t.reg 19 = s.reg 19
  scratch : t.reg 20 = s.reg 20
  actions : t.reg 21 = s.reg 21
  stop : t.reg 23 = s.reg 23
  memory : ∀ a, P a → t.mem.read8 a = s.mem.read8 a

variable {P : Word → Prop} {s t u : CPU} {base : Word}

theorem ScanFrame.trans (f : ScanFrame P s t) (g : ScanFrame P t u) : ScanFrame P s u :=
  ⟨g.stack.trans f.stack,
    g.node.trans f.node,
    g.tick.trans f.tick,
    g.events.trans f.events,
    g.scratch.trans f.scratch,
    g.actions.trans f.actions,
    g.stop.trans f.stop,
    fun a ha => (g.memory a ha).trans (f.memory a ha)⟩

theorem Frame.scan_frame (f : Frame s t) (P : Word → Prop) : ScanFrame P s t := by
  refine ⟨f.stack,
    f.node,
    f.args 18 (by decide) (by decide),
    f.args 19 (by decide) (by decide),
    f.args 20 (by decide) (by decide),
    f.args 21 (by decide) (by decide),
    f.args 23 (by decide) (by decide),
    fun a _ => ?_⟩
  rw [f.memory]

theorem Advanced.scan_frame (f : Advanced s t base) (P : Word → Prop) :
    ScanFrame P s t := by
  refine ⟨f.stack,
    f.node,
    f.args 18 (by decide) (by decide),
    f.args 19 (by decide) (by decide),
    f.args 20 (by decide) (by decide),
    f.args 21 (by decide) (by decide),
    f.stop,
    fun a _ => ?_⟩
  rw [f.memory]

theorem ScanFrame.actions_eq (h : ScanFrame P s t)
    (protect : ∀ i < 8, P (s.reg 21 + BitVec.ofNat 64 i)) : actionSize t = actionSize s := by
  rw [actionSize,actionSize,h.actions]
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  have eq := congrArg (fun v : BitVec 8 => v.getLsbD (bit%8))
    (h.memory _ (protect (bit/8) (by omega)))
  rw [← Crypto.HMACSHA256.ARM64.read64_byte t.mem _ ⟨bit/8,by omega⟩,
      ← Crypto.HMACSHA256.ARM64.read64_byte s.mem _ ⟨bit/8,by omega⟩] at eq
  simp only [BitVec.getLsbD_extractLsb',Nat.mod_lt bit (by decide : 0 < 8),
    decide_true,Bool.true_and,Nat.div_add_mod] at eq
  exact eq

end Discv5.Step.RISCV64
