import Proofs.Discv5SetEndpointRISCV64Registers

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)

def destination (i : Nat) : Register :=
  ([.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Register)[i]?.getD .x1

theorem destination_type (i : Nat) : RegisterType (destination i) = Address := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl

def restoreValue (s : Machine) (i : Nat) (v : Address) : Machine :=
  put s (destination i) (cast (destination_type i).symm v)

end Discv5.SetEndpoint.RISCV64
