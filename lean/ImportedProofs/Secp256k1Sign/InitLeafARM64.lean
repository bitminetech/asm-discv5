import ImportedProofs.Secp256k1Sign.InitFrameARM64
import ImportedProofs.Secp256k1Sign.InitCopyARM64
import ImportedProofs.Secp256k1Sign.InitZeroARM64

namespace Discv5.Init.ARM64

open Discv5.Baseline (Address)
open Arm64

set_option maxRecDepth 30000
set_option maxHeartbeats 1900000

variable {l : LinkLayout} {f : Frame} {e : Edge} {s t : State} {n : Nat}

abbrev After (f : Frame) (e : Edge) (t : State) := At f t (site e + 4)

theorem Zeroed.after {tr : List Zero.ARM64.Observation}
    (h : At f s (site e)) (entry : Zero.ARM64.Entry (invoke l f e s))
    (done : Zeroed n (invoke l f e s) t tr) :
    After f e t := by
  obtain ⟨pc,kept⟩ := _root_.ARM64.discv5_zero.equal.abi _ _ _ entry done.1
  exact ⟨⟨done.1.2.2,(congrArg State.sp kept).trans h.stack,
    (congrArg (fun a => a.readReg64 .x19) kept).trans h.config,
    (congrArg (fun a => a.readReg64 .x20) kept).trans h.stage,
    (congrArg (fun a => a.readReg64 .x21) kept).trans h.output⟩,
    pc.trans (h.link (l := l))⟩

theorem Copied.after {tr : List Copy.ARM64.Observation}
    (h : At f s (site e)) (entry : Copy.ARM64.Entry (invoke l f e s))
    (done : Copied n (invoke l f e s) t tr) :
    After f e t ∧ t.readReg64 .x0 = s.readReg64 .x0 + s.readReg64 .x2 := by
  have ret := (_root_.ARM64.discv5_copy.equal.reference _ _ _ entry done.1).1
  constructor
  case right =>
    change t.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 (s.readReg64 .x2).toNat at ret
    simpa using ret
  obtain ⟨pc,kept⟩ := _root_.ARM64.discv5_copy.equal.abi _ _ _ entry done.1
  exact ⟨⟨done.1.2.2,(congrArg State.sp kept).trans h.stack,
    (congrArg (fun a => a.readReg64 .x19) kept).trans h.config,
    (congrArg (fun a => a.readReg64 .x20) kept).trans h.stage,
    (congrArg (fun a => a.readReg64 .x21) kept).trans h.output⟩,
    pc.trans (h.link (l := l))⟩

end Discv5.Init.ARM64
