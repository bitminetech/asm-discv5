import Models.Discv5SetEndpointRISCV64Boundary

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

def resultCode (failed : Bool) : Address := if failed then 1#64 else 0#64

def Result (p : Placement) (s t : Machine) : Prop :=
  let expected := Discv5.SetEndpoint.update (Discv5.EntrySet.RISCV64.oldEntries p s) (requestedEntries p s)
  t.regs.get? .x10 = some (resultCode expected.1) ∧
    mappedBytes (view p t) (Discv5.EntrySet.RISCV64.countAddress s) 8 = BitVec.ofNat 64 expected.2.length ∧
    Discv5.EntrySet.RISCV64.entries p s t expected.2.length = expected.2

end Discv5.SetEndpoint.RISCV64
