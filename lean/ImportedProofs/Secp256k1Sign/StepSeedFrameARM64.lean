import ImportedProofs.Secp256k1Sign.StepSeedAccessARM64
import ImportedProofs.Secp256k1Sign.StepSecondPassARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.Reseed.ARM64

theorem Reseeding.Return.preserved {sha word tr u}
    (r : Reseeding.Return (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word
      (seedEntry l base t) u i tr)
    (h : BeforeReseed base s t (now s)) (ok : s.status = .Running)
    (apart : ∀ p, P p → ¬Within (s.readReg64 .x19+152) 8 p ∧
      ¬Within (s.readReg64 (.gpr 22)) 32 p ∧
      ¬(stackRegion (seedEntry l base t)).Contains p ∧ ¬(keyRegion (seedEntry l base t)).Contains p) :
    ScanFrame P s u := by
  refine ⟨r.abi.stack.trans h.stack,
    (congrFun r.abi.nonvolatile 1).trans (h.args 19 (by decide)),
    (congrFun r.abi.nonvolatile 2).trans (h.args 20 (by decide)),
    (congrFun r.abi.nonvolatile 3).trans (h.args 21 (by decide)),
    (congrFun r.abi.nonvolatile 4).trans (h.args 22 (by decide)),
    (congrFun r.abi.nonvolatile 5).trans (h.args 23 (by decide)),
    (congrFun r.abi.nonvolatile 7).trans (h.args 25 (by decide)),
    r.running.trans ok.symm,?_⟩
  intro p hp
  obtain ⟨old,off,stack,key⟩ := apart p hp
  refine (r.frame p stack key).trans ?_
  change t.mem.cells p = s.mem.cells p
  rw [h.memory,clock_outside _ _ old off]

end Discv5.Step.ARM64
