import Proofs.Discv5DeriveKeysARM64Chain

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Baseline (Region)
open Crypto.HKDFSHA256 (ExpandData)

variable {s t u : State} {secret : ByteArray} {b : Setup}

structure Loan (b : Setup) (layout : LinkLayout) (s v : State) : Prop where
  pc : v.pc = s.pc + BitVec.ofInt 64 (b.edge.destinationOffset layout)
  link : v.readReg64 .lr = b.link s
  stack : v.sp = frameSP s
  challenge : v.readReg64 .x21 = (buffers s).challenge
  ids : v.readReg64 .x22 = (buffers s).ids
  destination : v.readReg64 .x23 = (buffers s).keys
  spills : Saved s v.mem
  outside : ∀ p, ¬ (Discv5.DeriveKeys.ARM64.stack s).Contains p →
    v.mem.cells p = s.mem.cells p
  live : v.status = .Running
  progress : Forward s.mem v.mem

theorem Staged.loan (stage : Staged b s t u) (layout : LinkLayout) (valid : Layout s) :
    Loan b layout s (b.child layout s u) := by
  have h := stage.active
  refine ⟨rfl, b.continuation layout s u stage.pc, h.stack,
    h.challenge, h.ids, h.destination, h.spills,
    b.away layout h valid, h.live, h.progress⟩

structure ExtractSite (layout : LinkLayout) (s v : State) (secret : ByteArray) : Prop
    extends Loan .extract layout s v where
  saltPtr : v.readReg64 .x0 = workspace s + 64#64
  pointPtr : v.readReg64 .x1 = workspace s
  scratchPtr : v.readReg64 .x2 = workspace s + 152#64
  prkPtr : v.readReg64 .x3 = workspace s + 312#64
  data : ExtractData v.mem (workspace s) (inputs s) secret

theorem ExtractReady.dispatch (ready : ExtractReady s t u secret) (valid : Layout s) (layout : LinkLayout) :
    ExtractSite layout s (Setup.extract.child layout s u) secret := by
  have av := ready.stage.prepared.args
  simp only [Setup.arguments, ready.source.stack, Prod.mk.injEq] at av
  obtain ⟨a0, a1, a2, a3, _⟩ := av
  have keep := Setup.extract.retained layout ready.stage.active (lo := 0) (hi := 752) (by decide)
  refine ⟨ready.stage.loan layout valid, ?_, ?_, ?_, ?_,
    ready.data.keep keep⟩
  · exact a0
  · exact a1
  · exact a2
  · exact a3

structure ExpandSite (layout : LinkLayout) (s v : State) (secret : ByteArray) : Prop
    extends Loan .expand layout s v where
  prkPtr : v.readReg64 .x0 = workspace s + 288#64
  infoPtr : v.readReg64 .x1 = workspace s + 344#64
  lengthPtr : v.readReg64 .x2 = workspace s + 464#64
  scratchPtr : v.readReg64 .x3 = workspace s + 472#64
  outputPtr : v.readReg64 .x4 = workspace s + 696#64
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
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4

end Discv5.DeriveKeys.ARM64
