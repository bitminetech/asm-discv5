import ImportedProofs.Discv5OnNodes.RISCV64FrameA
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

theorem travel_knownTotal (base answer : Address) (s : Machine) :
    Travel s (knownTotalState base answer s) := by
  unfold knownTotalState
  exact (Travel.branch _ _)

theorem travel_atCap (base pos endAt : Address) (s : Machine) :
    Travel s (atCapState base pos endAt s) := by
  unfold atCapState
  exact (Travel.branch _ _)

theorem travel_positive (base answer : Address) (s : Machine) :
    Travel s (positiveState base answer s) := by
  unfold positiveState
  exact (Travel.branch _ _)

theorem travel_needMore (base pos endAt : Address) (s : Machine) :
    Travel s (needMoreState base pos endAt s) := by
  unfold needMoreState
  exact (Travel.branch _ _)

theorem travel_readSize (base word : Address) (s : Machine) :
    Travel s (readSizeState base word s) := by
  unfold readSizeState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_takeTotal (base v10 : Address) (s : Machine) :
    Travel s (takeTotalState base v10 s) := by
  unfold takeTotalState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_readKind (base v10 word : Address) (s : Machine) :
    Travel s (readKindState base v10 word s) := by
  unfold readKindState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))

theorem travel_selectRequest (base v10 : Address) (s : Machine) :
    Travel s (selectRequestState base v10 s) := by
  unfold selectRequestState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))

theorem travel_getState (base word : Address) (s : Machine) :
    Travel s (getStateState base word s) := by
  unfold getStateState
  exact (Travel.advance _ _ _ _ (by decide))

end Discv5.OnNodes.RISCV64
