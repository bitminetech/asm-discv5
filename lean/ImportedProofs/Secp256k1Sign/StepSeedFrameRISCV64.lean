import ImportedProofs.Secp256k1Sign.StepSeedAccessRISCV64
import ImportedProofs.Secp256k1Sign.StepSecondPassRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.Reseed.RISCV64

theorem Reseeding.Return.preserved {layout ordinary p which m plan tr u final}
    (r : Reseeding.Return layout ordinary p which (base + relative l .reseed)
      (seedEntry l base t) m i plan tr u final)
    (h : BeforeReseed base s t (now s))
    (apart : ∀ q, P q → ¬Within (s.reg 9+152) 8 q ∧ ¬Within (s.reg 20) 32 q ∧
      Init.RISCV64.SeedApart layout p which (base + relative l .reseed) (seedEntry l base t) q) :
    ScanFrame P s u := by
  have reg (k : Reg) (ne : k ≠ 1) : (seedEntry l base t).reg k = t.reg k := by
    have nz : 1 ≠ k.toNat := by
      intro eq
      exact ne (BitVec.eq_of_toNat_eq eq.symm)
    simp [seedEntry,entryState,CPU.reg,CPU.put,nz]
  refine ⟨r.sp.trans ((reg 2 (by decide)).trans h.stack),
    (r.saved (9,16) (by decide) (by decide)).trans
      ((reg 9 (by decide)).trans h.node),
    (r.saved (18,24) (by decide) (by decide)).trans
      ((reg 18 (by decide)).trans (h.args 18 (by decide))),
    (r.saved (19,32) (by decide) (by decide)).trans
      ((reg 19 (by decide)).trans (h.args 19 (by decide))),
    (r.saved (20,40) (by decide) (by decide)).trans
      ((reg 20 (by decide)).trans (h.args 20 (by decide))),
    (r.saved (21,48) (by decide) (by decide)).trans
      ((reg 21 (by decide)).trans (h.args 21 (by decide))),
    (r.saved (23,64) (by decide) (by decide)).trans
      ((reg 23 (by decide)).trans (h.args 23 (by decide))),?_⟩
  intro q hq
  obtain ⟨old,off,sep⟩ := apart q hq
  refine (r.outside _ sep).trans ?_
  have mem : (seedEntry l base t).mem = t.mem := by simp [seedEntry,entryState,CPU.put]
  rw [mem,h.memory]
  exact Crypto.ARM64.Imported.read8_of_cell _ (clock_outside (time := now s)
    (actions := s.reg 21) s.mem q old off)

end Discv5.Step.RISCV64
