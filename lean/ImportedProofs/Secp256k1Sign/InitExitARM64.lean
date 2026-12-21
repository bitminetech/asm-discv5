import ImportedProofs.Secp256k1Sign.InitDecisionARM64
import ImportedProofs.Secp256k1Sign.InitFinishARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window StateBytes)

set_option maxRecDepth 38000
set_option maxHeartbeats 2900000
attribute [local irreducible] reference

def resultBytes (s t : State) := window t.mem.read8 (frame s).output

structure Result (s v t : State) (c : Config) : Prop where
  abi : Discv5.RecordBuild.ARM64.Returned s t
  memory : t.mem = v.mem
  answer : Effect c (t.readReg64 .x0) (resultBytes s s) (resultBytes s t)

variable {s v t : State} {c : Config} {code : Address}

theorem Settled.finish (h : Settled (frame s) v c (resultBytes s s) code)
    (stack : RecordChange.ARM64.StackSaved s v) (access : ExitAccess v) :
    Result s v (runDecoded leave v) c := by
  obtain ⟨abi,mem,status⟩ := finish_frame stack h.ready access
  refine ⟨abi,mem,?_⟩
  unfold resultBytes
  rw [status,mem]
  exact h.effect

theorem Result.agree {u w y : State} {b : Config} (h : Result s v t c) (k : Result u w y b)
    (pub : Public c b) (prior : Agree (resultBytes s s) (resultBytes u u)) :
    t.readReg64 .x0 = y.readReg64 .x0 ∧ Agree (resultBytes s t) (resultBytes u y) := by
  constructor
  · rw [h.answer.status,k.answer.status,pub.status]
  · intro i hi showByte
    rw [h.answer.result i hi,k.answer.result i hi]
    exact pub.output prior i hi showByte

end Discv5.Init.ARM64
