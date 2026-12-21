import ImportedProofs.Secp256k1Sign.InitLeafX86_64
import ImportedProofs.Secp256k1Sign.InitPacked
import ImportedProofs.Secp256k1Sign.InitPublicKeyX86_64

namespace Discv5.Init.X86_64.KeyCall

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)

set_option maxRecDepth 35000
set_option maxHeartbeats 2200000
attribute [local irreducible] Point.mul

variable {l : LinkLayout} {f : Frame} {s t : Cpu} {c : Config} {p : Address}

def Outcome (c : Config) (f : Frame) (t : Cpu) :=
  match c.scalar with
  | none => t.regs.get .rax = 4
  | some d => t.regs.get .rax = 0 ∧ Encoded (byteView t.mem) (f.stage + 32) d

theorem Return.resume {scope} {key : Entry p (invoke l f .publicKey s) c scope}
    {env tick tr} (h : At f s (site .publicKey)) (dst : s.regs.get .rsi = f.stage + 32)
    (r : Return key env tick t tr) : After f .publicKey t ∧ Outcome c f t := by
  obtain ⟨answer,post⟩ := r.post
  have direction := congrArg (fun a => a.2.2.2.2.2) r.ran.platform
  have sp : t.regs.get .rsp = f.sp := by
    have k : t.regs.get .rsp = s.regs.get .rsp - 8#64 + 8#64 := post.stack
    rw [k,h.stack,BitVec.sub_add_cancel]
  refine ⟨⟨⟨post.live,direction.trans h.direction,sp,
    (post.saved 0).trans h.config,(post.saved 1).trans h.stage,
    (post.saved 2).trans h.output⟩,post.continuation.trans (pushed l .publicKey f s)⟩,?_⟩
  have arg : (invoke l f .publicKey s).regs.get .rsi = f.stage + 32 := dst
  have result := r.result
  rw [arg,Config.keyResult] at result
  unfold Outcome
  cases k : c.scalar <;> rw [k] at result <;> exact result

end Discv5.Init.X86_64.KeyCall
