import Proofs.Discv5DeriveKeysX86_64Chain

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.Baseline (Region)
open Crypto.HKDFSHA256 (ExpandData)

variable {s t u : Cpu} {secret : ByteArray} {b : Setup}

structure Loan (b : Setup) (layout : LinkLayout) (s v : Cpu) : Prop where
  pc : v.rip = s.rip + BitVec.ofInt 64 (b.edge.destinationOffset layout)
  link : returnPC v = b.link s
  stack : v.regs.get .rsp = frameSP s - 8#64
  challenge : v.regs.get .r12 = (buffers s).challenge
  ids : v.regs.get .r13 = (buffers s).ids
  destination : v.regs.get .r14 = (buffers s).keys
  spills : Saved s v.mem
  outside : ∀ p, ¬ (Discv5.DeriveKeys.X86_64.stack s).Contains p →
    (byteView v.mem).cells p = (byteView s.mem).cells p
  live : v.ms = none
  direction : v.flags.df = false

theorem Staged.loan (stage : Staged b s t u) (layout : LinkLayout) (valid : Layout s) :
    Loan b layout s (b.child layout s u) := by
  have h := stage.active
  refine ⟨rfl, b.continuation layout s u stage.pc, congrArg (· - 8#64) h.stack,
    h.challenge, h.ids, h.destination, b.edge.saved layout s u h.stack h.spills,
    b.away layout h valid, h.live, h.direction⟩

structure ExtractSite (layout : LinkLayout) (s v : Cpu) (secret : ByteArray) : Prop
    extends Loan .extract layout s v where
  saltPtr : v.regs.get .rdi = workspace s + 64#64
  pointPtr : v.regs.get .rsi = workspace s
  scratchPtr : v.regs.get .rdx = workspace s + 152#64
  prkPtr : v.regs.get .rcx = workspace s + 312#64
  data : ExtractData (byteView v.mem) (workspace s) (inputs s) secret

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

structure ExpandSite (layout : LinkLayout) (s v : Cpu) (secret : ByteArray) : Prop
    extends Loan .expand layout s v where
  prkPtr : v.regs.get .rdi = workspace s + 288#64
  infoPtr : v.regs.get .rsi = workspace s + 344#64
  lengthPtr : v.regs.get .rdx = workspace s + 464#64
  scratchPtr : v.regs.get .rcx = workspace s + 472#64
  outputPtr : v.regs.get .r8 = workspace s + 696#64
  data : ∀ frame : Region, ExpandData (expandRegions (workspace s) frame)
    (byteView v.mem) (keyList (inputs s) secret) (context (inputs s)) 32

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

end Discv5.DeriveKeys.X86_64
