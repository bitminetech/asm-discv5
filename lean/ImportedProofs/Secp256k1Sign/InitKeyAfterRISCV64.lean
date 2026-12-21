import ImportedProofs.Secp256k1Sign.InitLeafRISCV64
import ImportedProofs.Secp256k1Sign.InitPacked
import ImportedProofs.Secp256k1Sign.InitPublicKeyRISCV64

namespace Discv5.Init.RISCV64.KeyCall

open Crypto.RISCV64 (CPU)
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)

set_option maxRecDepth 35000
set_option maxHeartbeats 2200000
attribute [local irreducible] Point.mul

variable {l : LinkLayout} {f : Frame} {s t : CPU} {c : Config} {p : Address}

def Outcome (c : Config) (f : Frame) (t : CPU) :=
  match c.scalar with
  | none => t.reg 10 = 4
  | some d => t.reg 10 = 0 ∧ Encoded t.mem (f.stage + 32) d

theorem Return.resume {policy}
    {key : Discv5.Imported.Secp256k1PublicKey.RISCV64.CallIn p policy}
    {env tr out} (h : At f s (site .publicKey)) (dst : s.reg 11 = f.stage + 32)
    (entered : key.cpu = invoke l f .publicKey s)
    (r : Return key env c out tr) : After f .publicKey out.1 ∧ Outcome c f out.1 := by
  have fixed : Fixed f key.cpu := by rw [entered];exact h.invoke_fixed
  have back : key.cpu.reg 1 = f.back .publicKey := by rw [entered];exact h.link
  refine ⟨⟨⟨r.post.sp.trans fixed.stack,
    (r.post.saved ⟨2,9⟩ (by decide)).trans fixed.config,
    (r.post.saved ⟨3,18⟩ (by decide)).trans fixed.stage,
    (r.post.saved ⟨4,19⟩ (by decide)).trans fixed.output⟩,r.ran.returned.trans back⟩,?_⟩
  have arg : key.cpu.reg 11 = f.stage + 32 := by
    rw [entered,← dst]
    simp (config := {decide := true}) [invoke,entryState,Crypto.RISCV64.CPU.put,Crypto.RISCV64.CPU.reg]
  have result := r.result
  rw [arg,Config.keyResult] at result
  unfold Outcome
  cases k : c.scalar <;> rw [k] at result <;> exact result

end Discv5.Init.RISCV64.KeyCall
