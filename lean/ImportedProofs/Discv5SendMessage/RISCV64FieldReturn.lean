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

theorem copy_resume {trace}
    (call : FieldCall p s child l .copy base next code)
    (run : PacketEncode.RISCV64.CopyEffect (copyPlacement p) (childPC base .copy) child t trace) : Resumed l s t base next := by
  have ret : Copy.RISCV64.link child = sitePC base next := by
    unfold Copy.RISCV64.link
    rw [call.link]
    rfl
  exact ⟨run.run.returns.trans (congrArg some ret),⟨
    (run.keep.protectedRegisters .x26 rfl).trans call.work,
    (run.keep.protectedRegisters .x9 rfl).trans call.peer,
    (run.keep.protectedRegisters .x18 rfl).trans call.endpoint,
    (run.keep.protectedRegisters .x21 rfl).trans call.state,
    (run.keep.protectedRegisters .x20 rfl).trans call.head,
    run.sp.trans call.sp⟩,
    (run.keep.protectedRegisters .x19 rfl).trans call.slot,
    (run.keep.protectedRegisters .x22 rfl).trans call.probe⟩

theorem prefix_resume {trace}
    (call : FieldCall p s child l .storeBE base next code)
    (run : PrefixEffect (seqPlacement p) (childPC base .storeBE) child t trace) : Resumed l s t base next := by
  have ret : StoreBE.RISCV64.link child = sitePC base next := by
    unfold StoreBE.RISCV64.link
    rw [call.link]
    rfl
  exact ⟨run.run.returns.trans (congrArg some ret),⟨
    (run.keep.protectedRegisters .x26 rfl).trans call.work,
    (run.keep.protectedRegisters .x9 rfl).trans call.peer,
    (run.keep.protectedRegisters .x18 rfl).trans call.endpoint,
    (run.keep.protectedRegisters .x21 rfl).trans call.state,
    (run.keep.protectedRegisters .x20 rfl).trans call.head,
    run.sp.trans call.sp⟩,
    (run.keep.protectedRegisters .x19 rfl).trans call.slot,
    (run.keep.protectedRegisters .x22 rfl).trans call.probe⟩

end Discv5.SendMessage.RISCV64
