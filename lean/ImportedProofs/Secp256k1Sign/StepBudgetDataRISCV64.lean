import ImportedProofs.Secp256k1Sign.StepScalarDataRISCV64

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


def budgetRows (output : Word) (count : Nat) : ReadRows :=
  [[],[Access.read (output+0) .double],[],[],[],[],[],[]].take count

theorem budget_data (s : CPU) :
    cursorData (capacityOps base s) s =
      budgetRows (s.reg 21) (capacityOps base s).length := by
  unfold capacityOps
  split
  next pc =>
    unfold budgetPath
    split_ifs <;> simp only [cursorData_append,capacity_data] <;> rfl
  · rfl

end Discv5.Step.RISCV64
