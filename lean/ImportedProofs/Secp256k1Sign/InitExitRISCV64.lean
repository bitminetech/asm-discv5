import ImportedProofs.Secp256k1Sign.InitDecisionRISCV64
import ImportedProofs.Secp256k1Sign.InitFinishRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window StateBytes)

set_option maxRecDepth 38000
set_option maxHeartbeats 2900000
attribute [local irreducible] reference

def resultBytes (s t : CPU) := window t.mem.read8 (frame s).output

structure Result (s v t : CPU) (c : Config) : Prop where
  abi : WrapperReturnABI s t
  memory : t.mem = v.mem
  answer : Effect c (t.reg 10) (resultBytes s s) (resultBytes s t)

variable {s v t : CPU} {c : Config} {code : Address}

theorem Settled.finish (h : Settled (frame s) v c (resultBytes s s) code)
    (stack : StackSaved s v) (even : s.reg 1 &&& ~~~(1#64) = s.reg 1) :
    Result s v (exitState v) c := by
  obtain ⟨abi,mem,status⟩ := finish_frame stack h.ready even
  refine ⟨abi,mem,?_⟩
  unfold resultBytes
  rw [status,mem]
  exact h.effect

theorem Result.agree {u w y : CPU} {b : Config} (h : Result s v t c) (k : Result u w y b)
    (pub : Public c b) (prior : Agree (resultBytes s s) (resultBytes u u)) :
    t.reg 10 = y.reg 10 ∧ Agree (resultBytes s t) (resultBytes u y) := by
  constructor
  · rw [h.answer.status,k.answer.status,pub.status]
  · intro i hi showByte
    rw [h.answer.result i hi,k.answer.result i hi]
    exact pub.output prior i hi showByte

end Discv5.Init.RISCV64
