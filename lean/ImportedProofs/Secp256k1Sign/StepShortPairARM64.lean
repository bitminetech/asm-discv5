import ImportedProofs.Secp256k1Sign.StepReportARM64
import ImportedProofs.Secp256k1Sign.StepShortPermitARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

namespace Example

theorem comparable :
    Comparable held held .linuxNode 2097152 (cpu false) (cpu true) (input false) (input true) := by
  refine ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,?_⟩
  · intro space
    exact False.elim ((by decide : ¬65536 ≤ (8 : Nat)) space)
  · intro t w es _ _ ready
    rw [short] at ready
    contradiction

def Outcome (secret : Bool) (tr : Report) :=
  ∃ t x v, Observed held held held .linuxNode 2097152 (cpu secret) t x v (input secret) tr ∧
    v.readReg64 .x0 = 1 ∧ RolledBack (cpu secret) v (input secret)

theorem different :
    (cpu false).mem.read8 393224 ≠ (cpu true).mem.read8 393224 ∧
    (input false).tick.entropy ≠ (input true).tick.entropy := by
  constructor
  · decide +kernel
  · intro eq
    have := congrArg (fun a : Vector UInt8 32 => a[0]) eq
    exact (by decide : (0 : UInt8) ≠ 1) this

/-- Both machines contain the differing tick byte at the caller's actual address. -/
theorem paired : ∃ tr, Outcome false tr ∧ Outcome true tr ∧ tr.step.status = 1 := by
  obtain ⟨t,x,v,left,value,kept⟩ := witness false
  obtain ⟨t',x',v',right,value',kept'⟩ := witness true
  obtain ⟨tr,run⟩ := left.observe (permit false)
  obtain ⟨tr',run'⟩ := right.observe (permit true)
  have eq := run.same run' (permit false) (permit true) comparable
  subst tr'
  exact ⟨tr,⟨_,_,_,run,value,kept⟩,⟨_,_,_,run',value',kept'⟩,run.record.result.trans value⟩

end Example

end Discv5.Step.ARM64
