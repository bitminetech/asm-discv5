import ImportedProofs.Secp256k1Sign.StepReportRISCV64
import ImportedProofs.Secp256k1Sign.StepShortPermitRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

namespace Example

theorem comparable :
    Comparable held held .linuxNode 2097152 (cpu false) (cpu true) (input false) (input true) := by
  refine ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩⟩
  · intro space
    exact False.elim ((by decide : ¬65536 ≤ (8 : Nat)) space)

theorem access (secret : Bool) : ScanPermission .linuxNode 2097152 (cpu secret) (input secret) := by
  intro space
  exact False.elim ((by decide : ¬65536 ≤ (8 : Nat)) space)

def Outcome (secret : Bool) (tr : Report) :=
  ∃ t x v, Observed held held held .linuxNode 2097152 (cpu secret) t x v (input secret) tr ∧
    v.reg 10 = 1 ∧ RolledBack (cpu secret) v (input secret)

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
  obtain ⟨tr,run⟩ := left.observe (permit false) (access false)
  obtain ⟨tr',run'⟩ := right.observe (permit true) (access true)
  have eq := run.same run' (permit false) (permit true) comparable
  subst tr'
  exact ⟨tr,⟨_,_,_,run,value,kept⟩,⟨_,_,_,run',value',kept'⟩,run.record.result.trans value⟩

end Example

end Discv5.Step.RISCV64
