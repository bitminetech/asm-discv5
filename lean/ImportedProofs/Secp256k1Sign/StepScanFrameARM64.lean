import ImportedProofs.Secp256k1Sign.StepRetainARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

/-- Registers needed by the commit and the caller's protected bytes. -/
structure ScanFrame (P : Word → Prop) (s t : State) : Prop where
  stack : t.sp = s.sp
  node : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  tick : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  events : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  scratch : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  actions : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  stop : limit t = limit s
  live : t.status = s.status
  cells : ∀ a, P a → t.mem.cells a = s.mem.cells a

variable {P : Word → Prop} {s t u : State} {base : Word}

theorem ScanFrame.trans (f : ScanFrame P s t) (g : ScanFrame P t u) : ScanFrame P s u :=
  ⟨g.stack.trans f.stack,
    g.node.trans f.node,
    g.tick.trans f.tick,
    g.events.trans f.events,
    g.scratch.trans f.scratch,
    g.actions.trans f.actions,
    g.stop.trans f.stop,
    g.live.trans f.live,
    fun a ha => (g.cells a ha).trans (f.cells a ha)⟩

theorem Frame.scan_frame (f : Frame s t) (P : Word → Prop) : ScanFrame P s t := by
  refine ⟨f.stack,
    f.args 19 (by decide),
    f.args 20 (by decide),
    f.args 21 (by decide),
    f.args 22 (by decide),
    f.args 23 (by decide),
    f.args 25 (by decide),
    f.live,
    fun a _ => ?_⟩
  rw [f.memory]

theorem Advanced.scan_frame (f : Advanced s t base) (P : Word → Prop) :
    ScanFrame P s t := by
  refine ⟨f.stack,
    f.args 19 (by decide) (by decide),
    f.args 20 (by decide) (by decide),
    f.args 21 (by decide) (by decide),
    f.args 22 (by decide) (by decide),
    f.args 23 (by decide) (by decide),
    f.stop,
    f.live,
    fun a _ => ?_⟩
  rw [f.memory]

theorem ScanFrame.memory (f : ScanFrame P s t) (a : Word) (ha : P a) :
    t.mem.read8 a = s.mem.read8 a := by
  unfold Memory.read8
  rw [f.cells a ha]

theorem ScanFrame.read (f : ScanFrame P s t) (a : Word) (n : Nat)
    (protect : ∀ i < n, P (a + BitVec.ofNat 64 i)) (h : s.mem.canRead a n = true) :
    t.mem.canRead a n = true := by
  exact (canRead_cells_eq _ _ a n (fun i hi => f.cells _ (protect i hi))).trans h

theorem ScanFrame.actions_eq (h : ScanFrame P s t)
    (protect : ∀ i < 8, P (s.readReg64 (.gpr 23) + BitVec.ofNat 64 i)) : actionSize t = actionSize s := by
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

end Discv5.Step.ARM64
