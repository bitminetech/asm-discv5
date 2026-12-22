import ImportedProofs.Secp256k1Sign.StepBackRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)

variable {b : Stream} {p n : Nat} {c : Command}

def loopHead (base : Word) (s : CPU) := ({ s with pc := base+444 } : CPU)

/-- State needed to resume the event loop at the end of a handler. -/
structure HandlerFrame (P : Word → Prop) (base : Word) (c : Command) (s t : CPU) (n : Nat) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (afterHandler c)
  cursor : t.reg 22 = s.reg 22
  stop : t.reg 23 = s.reg 23
  scratch : t.reg 20 = s.reg 20
  stack : t.reg 2 = s.reg 2
  bytes : ∀ j < n, RecordBuild.Change.window t.mem.read8 (s.reg 22) j =
    RecordBuild.Change.window s.mem.read8 (s.reg 22) j
  kept : ∀ q, P q → t.mem.read8 q = s.mem.read8 q

theorem HandlerFrame.remaining (h : HandlerFrame P base c s t n)
    (cur : Cursor s.mem.read8 (s.reg 22) (s.reg 23) b p n es) :
    let u := loopHead base t
    u.pc = base+444 ∧ u.reg 2 = s.reg 2 ∧
      u.reg 20 = s.reg 20 ∧ Cursor u.mem.read8 (u.reg 22) (u.reg 23) b p n es := by
  refine ⟨rfl,h.stack,h.scratch,?_⟩
  change Cursor t.mem.read8 (t.reg 22) (t.reg 23) b p n es
  rw [h.cursor,h.stop]
  exact cur.transport h.bytes

theorem HandlerFrame.jump (h : HandlerFrame P base c s t n) (code : Installed l base t) :
    let ops := (backCode c).map ordinary
    let u := loopHead base t
    Run l base t ops u ∧ (∃ block : List Site, block.length = ops.length ∧ LogicalLocalPath l base t block u) ∧
      Installed l base u := by
  have run : Run l base t ((backCode c).map ordinary) (loopHead base t) :=
    ⟨code,back_fragment l c h.pc,back_effect c h.pc⟩
  exact ⟨run,run.replay ⟨.inl rfl,trivial⟩⟩

end Discv5.Step.RISCV64
