import ImportedProofs.Discv5OnNodes.RISCV64FrameD
noncomputable section

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

theorem travel_purpose (base word : Address) (s : Machine) :
    Travel s (purposeState base word s) := by
  unfold purposeState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_which (base word : Address) (s : Machine) :
    Travel s (whichState base word s) := by
  unfold whichState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_oldTotal (base word : Address) (s : Machine) :
    Travel s (oldTotalState base word s) := by
  unfold oldTotalState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_seen (base word : Address) (s : Machine) :
    Travel s (seenState base word s) := by
  unfold seenState
  exact (Travel.advance _ _ _ _ (by decide))

end Discv5.OnNodes.RISCV64
