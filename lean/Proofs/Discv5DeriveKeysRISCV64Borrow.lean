import Proofs.Discv5DeriveKeysRISCV64Chain

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.Baseline (Region)
open Crypto.HKDFSHA256 (ExpandData)

variable {s t u : CPU} {secret : ByteArray} {b : Setup}

structure Loan (b : Setup) (layout : LinkLayout) (s v : CPU) : Prop where
  pc : v.pc = s.pc + BitVec.ofInt 64 (b.edge.destinationOffset layout)
  link : v.reg 1 = b.link s
  stack : v.reg 2 = frameSP s
  challenge : v.reg 19 = (buffers s).challenge
  ids : v.reg 20 = (buffers s).ids
  destination : v.reg 21 = (buffers s).keys
  spills : Saved s v.mem
  outside : ∀ p, ¬ (Discv5.DeriveKeys.RISCV64.stack s).Contains p →
    v.mem.cells p = s.mem.cells p
  gp : v.reg 3 = s.reg 3
  tp : v.reg 4 = s.reg 4
  progress : AccessFrame s.mem v.mem

theorem Staged.loan (stage : Staged b s t u) (layout : LinkLayout) (valid : Layout s) :
    Loan b layout s (b.child layout s u) := by
  have h := stage.active
  refine ⟨rfl, b.continuation layout s u stage.pc, ?_,
    ?_, ?_, ?_, h.spills,
    b.away layout h valid, ?_, ?_, h.progress⟩
  all_goals
    have gpr (j : Crypto.RISCV64.Reg) : (b.child layout s u).reg j =
        (u.put 1 (u.pc + 4#64)).reg j := rfl
    simp (config := {decide := true}) only [gpr, reg_put, ↓reduceIte]
  · exact h.stack
  · exact h.challenge
  · exact h.ids
  · exact h.destination
  · exact h.gp
  · exact h.tp

structure ExtractSite (layout : LinkLayout) (s v : CPU) (secret : ByteArray) : Prop
    extends Loan .extract layout s v where
  saltPtr : v.reg 10 = workspace s + 64#64
  pointPtr : v.reg 11 = workspace s
  scratchPtr : v.reg 12 = workspace s + 152#64
  prkPtr : v.reg 13 = workspace s + 312#64
  data : ExtractData v.mem (workspace s) (inputs s) secret

theorem ExtractReady.dispatch (ready : ExtractReady s t u secret) (valid : Layout s) (layout : LinkLayout) :
    ExtractSite layout s (Setup.extract.child layout s u) secret := by
  have av := ready.stage.prepared.args
  simp only [Setup.arguments, ready.source.stack, Prod.mk.injEq] at av
  obtain ⟨a0, a1, a2, a3, _⟩ := av
  have keep := Setup.extract.retained layout ready.stage.active (lo := 0) (hi := 752) (by decide)
  refine ⟨ready.stage.loan layout valid, ?_, ?_, ?_, ?_,
    ready.data.keep keep⟩
  all_goals
    have gpr (j : Crypto.RISCV64.Reg) : (Setup.extract.child layout s u).reg j =
        (u.put 1 (u.pc + 4#64)).reg j := rfl
    simp (config := {decide := true}) only [gpr, reg_put, ↓reduceIte, workspace, BitVec.add_assoc,
      BitVec.reduceAdd]
  · exact a0
  · exact a1
  · exact a2
  · exact a3

structure ExpandSite (layout : LinkLayout) (s v : CPU) (secret : ByteArray) : Prop
    extends Loan .expand layout s v where
  prkPtr : v.reg 10 = workspace s + 288#64
  infoPtr : v.reg 11 = workspace s + 344#64
  lengthPtr : v.reg 12 = workspace s + 464#64
  scratchPtr : v.reg 13 = workspace s + 472#64
  outputPtr : v.reg 14 = workspace s + 696#64
  data : ∀ frame : Region, ExpandData (expandRegions (workspace s) frame)
    v.mem (keyList (inputs s) secret) (context (inputs s)) 32

theorem ExpandReady.dispatch (ready : ExpandReady s t u secret) (valid : Layout s) (layout : LinkLayout) :
    ExpandSite layout s (Setup.expand.child layout s u) secret := by
  have av := ready.stage.prepared.args
  simp only [Setup.arguments, ready.source.stack, Prod.mk.injEq] at av
  obtain ⟨a0, a1, a2, a3, a4⟩ := av
  have keep := Setup.expand.retained layout ready.stage.active (lo := 0) (hi := 752) (by decide)
  refine ⟨ready.stage.loan layout valid, ?_, ?_, ?_, ?_, ?_,
    fun frame => keepExpand (ready.data frame) keep⟩
  all_goals
    have gpr (j : Crypto.RISCV64.Reg) : (Setup.expand.child layout s u).reg j =
        (u.put 1 (u.pc + 4#64)).reg j := rfl
    simp (config := {decide := true}) only [gpr, reg_put, ↓reduceIte, workspace, BitVec.add_assoc,
      BitVec.reduceAdd]
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4

end Discv5.DeriveKeys.RISCV64
