import ImportedProofs.Discv5SendMessage.RISCV64Minor

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.PacketEncode.RISCV64 (seqPlacement)
variable {base : Address} {next : SiteIndex} {child t : Machine}


open PacketEncode.RISCV64 (fixedRegs)

theorem copy_fixed {trace}
    (run : PacketEncode.RISCV64.CopyEffect (copyPlacement p) (childPC base .copy) child t trace) :
    fixedRegs t = fixedRegs child :=
  Prod.ext (run.keep.protectedRegisters .x3 rfl) (run.keep.protectedRegisters .x4 rfl)

theorem prefix_fixed {trace}
    (run : PrefixEffect (seqPlacement p) (childPC base .storeBE) child t trace) :
    fixedRegs t = fixedRegs child :=
  Prod.ext (run.keep.protectedRegisters .x3 rfl) (run.keep.protectedRegisters .x4 rfl)

end Discv5.SendMessage.RISCV64
