import ImportedProofs.Discv5OnNodes.RISCV64FrameC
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

theorem travel_childSpan (base word v18 : Address) (s : Machine) :
    Travel s (childSpanState base word v18 s) := by
  unfold childSpanState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))

theorem travel_repeatChild (base : Address) (s : Machine) :
    Travel s (repeatChildState base s) := by
  unfold repeatChildState
  exact (Travel.branch _ _)

theorem travel_five (base : Address) (s : Machine) :
    Travel s (fiveState base s) := by
  unfold fiveState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_chooseTotal (base v23 : Address) (s : Machine) :
    Travel s (chooseTotalState base v23 s) := by
  unfold chooseTotalState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_one (base : Address) (s : Machine) :
    Travel s (oneState base s) := by
  unfold oneState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_count (base v6 : Address) (s : Machine) :
    Travel s (countState base v6 s) := by
  unfold countState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_afterEnd (base : Address) (s : Machine) :
    Travel s (afterEndState base s) := by
  unfold afterEndState
  exact (Travel.branch _ _)

theorem travel_readNow (base word : Address) (s : Machine) :
    Travel s (readNowState base word s) := by
  unfold readNowState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_addSecond (base v5 : Address) (s : Machine) :
    Travel s (addSecondState base v5 s) := by
  unfold addSecondState
  exact (Travel.advance _ _ _ _ (by decide))

end Discv5.OnNodes.RISCV64
