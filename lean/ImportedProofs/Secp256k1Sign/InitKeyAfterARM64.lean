import ImportedProofs.Secp256k1Sign.InitLeafARM64
import ImportedProofs.Secp256k1Sign.InitPacked
import ImportedProofs.Secp256k1Sign.InitPublicReturnARM64

namespace Discv5.Init.ARM64.KeyCall

open Arm64
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)

set_option maxRecDepth 35000
set_option maxHeartbeats 2200000
attribute [local irreducible] Point.mul

variable {l : LinkLayout} {f : Frame} {s t : State} {c : Config} {p : Address}

def Outcome (c : Config) (f : Frame) (t : State) :=
  match c.scalar with
  | none => t.readReg64 .x0 = 4
  | some d => t.readReg64 .x0 = 0 ∧ Encoded t.mem (f.stage + 32) d

theorem Return.resume {tr}
    (h : At f s (site .publicKey)) (dst : s.readReg64 .x1 = f.stage + 32)
    (r : Return p (invoke l f .publicKey s) t c tr) :
    After f .publicKey t ∧ Outcome c f t := by
  refine ⟨⟨⟨r.live,r.stack.trans h.stack,
    (r.saved ⟨2,by decide⟩).trans h.config,
    (r.saved ⟨3,by decide⟩).trans h.stage,
    (r.saved ⟨4,by decide⟩).trans h.output⟩,r.pc.trans (h.link (l := l))⟩,?_⟩
  have arg : (invoke l f .publicKey s).readReg64 .x1 = f.stage + 32 := dst
  have result := r.result
  rw [arg,Config.keyResult] at result
  unfold Outcome
  cases k : c.scalar <;> rw [k] at result <;> exact result

end Discv5.Init.ARM64.KeyCall
