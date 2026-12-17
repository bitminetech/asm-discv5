import ImportedProofs.Discv5OnNodes.RISCV64Travel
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

theorem travel_scaled (base : Address) (j : Fin 4) (s : Machine) :
    Travel s (scaled base j s) := by
  unfold scaled
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))

theorem travel_item_uintResult (base answer : Address) (s : Machine) :
    Travel s (item_uintResultState base answer s) := by
  unfold item_uintResultState
  exact (Travel.branch _ _)

theorem travel_msg_field_2Result (base answer : Address) (s : Machine) :
    Travel s (msg_field_2ResultState base answer s) := by
  unfold msg_field_2ResultState
  exact (Travel.branch _ _)

theorem travel_request_matchResult (base answer : Address) (s : Machine) :
    Travel s (request_matchResultState base answer s) := by
  unfold request_matchResultState
  exact (Travel.branch _ _)

theorem travel_idSize (base : Address) (v : Address) (s : Machine) :
    Travel s (idSizeState base v s) := by
  unfold idSizeState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_kind (base : Address) (v : Address) (s : Machine) :
    Travel s (kindState base v s) := by
  unfold kindState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_forLookup (base : Address) (v : Address) (s : Machine) :
    Travel s (forLookupState base v s) := by
  unfold forLookupState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_inactive (base answer : Address) (s : Machine) :
    Travel s (inactiveState base answer s) := by
  unfold inactiveState
  exact (Travel.branch _ _)

theorem travel_items (base pos endAt : Address) (s : Machine) :
    Travel s (itemsState base pos endAt s) := by
  unfold itemsState
  exact (Travel.branch _ _)

end Discv5.OnNodes.RISCV64
