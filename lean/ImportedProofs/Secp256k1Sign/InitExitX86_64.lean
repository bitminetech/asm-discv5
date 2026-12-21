import ImportedProofs.Secp256k1Sign.InitDecisionX86_64
import ImportedProofs.Secp256k1Sign.InitFinishX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window StateBytes)

set_option maxRecDepth 38000
set_option maxHeartbeats 2900000
attribute [local irreducible] reference

def resultBytes (s t : Cpu) := window t.mem.read (frame s).output

structure Result (s v t : Cpu) (c : Config) : Prop where
  abi : Discv5.IDVerify.X86_64.CallerABI.Returned s v t
  memory : t.mem = v.mem
  answer : Effect c (t.regs.rax) (resultBytes s s) (resultBytes s t)

variable {s v t : Cpu} {c : Config} {code : Address}

theorem Settled.finish (h : Settled (frame s) v c (resultBytes s s) code)
    (stack : RecordBuild.X86_64.Saved s v) (live : s.ms = none)
    (target : canonical (Discv5.IDVerify.X86_64.CallerABI.returnPC s) = true) :
    Result s v (execute leave v) c := by
  obtain ⟨abi,mem,status⟩ := finish_frame stack live h.ready target
  refine ⟨abi,mem,?_⟩
  unfold resultBytes
  rw [status,mem]
  exact h.effect

theorem Result.agree {u w y : Cpu} {b : Config} (h : Result s v t c) (k : Result u w y b)
    (pub : Public c b) (prior : Agree (resultBytes s s) (resultBytes u u)) :
    t.regs.rax = y.regs.rax ∧ Agree (resultBytes s t) (resultBytes u y) := by
  constructor
  · rw [h.answer.status,k.answer.status,pub.status]
  · intro i hi showByte
    rw [h.answer.result i hi,k.answer.result i hi]
    exact pub.output prior i hi showByte

end Discv5.Init.X86_64
