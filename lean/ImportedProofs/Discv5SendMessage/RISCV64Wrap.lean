import ImportedProofs.Discv5SendMessage.RISCV64Compare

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


variable {k : Input} {c : Context p l i code} {f : Context p l k code} {initial other : Machine}
    {e e' : Event}

open Discv5.Bucket.RISCV64 (slotAddress stack)

theorem Comparable.wrapper (same : Comparable c f initial other) :
    labels c.base l initial i = labels f.base l other k := by
  have eq := same.start
  have ptr := same.left.sp.symm.trans same.right.sp
  have enter : firstTrace c.base initial l.scratch.base = firstTrace f.base other l.scratch.base := by
    have saved (n : Nat) : spillTrace initial c.base n = spillTrace other f.base n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [spillTrace,spillTrace]
        split
        · rw [ih,slotAddress,slotAddress,stack,stack,ptr,eq]
        · exact ih
    rw [firstTrace,firstTrace,saved,eq]
    rfl
  have out : returnTrace initial c.base = returnTrace other f.base := by
    simp only [returnTrace,exitTrace,restoreTrace,slotAddress,stack,ptr,eq]
  unfold labels frontLabels ivLabels queueLabels
  rw [enter,out,eq,same.choices.found,same.choices.size]

end Discv5.SendMessage.RISCV64
