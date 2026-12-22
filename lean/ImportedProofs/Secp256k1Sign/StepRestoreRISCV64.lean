import ImportedProofs.Secp256k1Sign.StepSuccessRISCV64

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

open Discv5.RecordChange.RISCV64 (WrapperReturnABI)

def restored (s : CPU) := RecordChange.RISCV64.exitState s

def HeldStack (P : Word → Prop) (s : CPU) :=
  RecordBuild.Change.covers P (frameSP s) 104

theorem restore_abi
    (span : HeldStack P s) (save : Stable P (opened s) t)
    (top : t.reg 2 = s.reg 2 - 112)
    (even : s.reg 1 &&& ~~~(1#64) = s.reg 1)
    (gp : t.reg 3 = s.reg 3) (tp : t.reg 4 = s.reg 4) :
    WrapperReturnABI s (restored t) ∧ (restored t).mem = t.mem ∧
      (restored t).reg 10 = t.reg 10 := by
  have stack : RecordChange.RISCV64.StackSaved s t := by
    refine ⟨?_,gp,tp⟩
    intro j hj
    refine (save _ (span j hj)).trans ?_
    have openedMem : (opened s).mem = saveFrame s := (open_frame s).memory
    rw [openedMem,(RecordChange.RISCV64.open_frame s).memory]
    rfl
  obtain ⟨abi,mem⟩ := RecordChange.RISCV64.finish_frame stack top even
  exact ⟨abi,mem,(RecordChange.RISCV64.exit_effect t).status⟩

end Discv5.Step.RISCV64
