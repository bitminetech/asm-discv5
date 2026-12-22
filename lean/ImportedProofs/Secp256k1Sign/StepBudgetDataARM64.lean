import ImportedProofs.Secp256k1Sign.StepScalarDataARM64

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


def budgetRows (output : Word) (count : Nat) : ReadRows :=
  [[],[⟨false,output+0,8⟩],[],[],[],[],[],[],[]].take count

theorem budget_data (s : State) :
    cursorData (capacityOps base s) s =
      budgetRows (s.readReg64 (.gpr 23)) (capacityOps base s).length := by
  unfold capacityOps
  split
  next pc =>
    unfold budgetPath
    split_ifs <;> simp only [cursorData_append,capacity_data] <;> rfl
  · rfl

end Discv5.Step.ARM64
