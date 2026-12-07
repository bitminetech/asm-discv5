import Proofs.Discv5ENRTextDecodeRISCV64Reference
import Proofs.Discv5ENRTextDecodeRISCV64Effects
import Proofs.Discv5ENRTextDecodeRISCV64Failure

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stackPointer)

def firstScan (p : Placement) (s : Machine) (base input output : Address) :=
  linear (checkedBody p (spilled p s base 13) base input output) .x6 0 (base+114#64)

def bodyAddress (p : Placement) (s : Machine) (base input output : Address) :=
  inputAddress p (spilled p s base 13) base input output + 4#64

end Discv5.ENRTextDecode.RISCV64
