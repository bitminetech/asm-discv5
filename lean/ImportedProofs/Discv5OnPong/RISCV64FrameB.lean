import ImportedProofs.Discv5OnPong.RISCV64Travel
noncomputable section

namespace Discv5.OnPong.RISCV64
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

theorem travel_takeSeq (base v10 : Address) (s : Machine) :
    Travel s (takeSeqState base v10 s) := by
  unfold takeSeqState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_takeRequest (base v10 : Address) (s : Machine) :
    Travel s (takeRequestState base v10 s) := by
  unfold takeRequestState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_readKind (base v10 word : Address) (s : Machine) :
    Travel s (readKindState base v10 word s) := by
  unfold readKindState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))

theorem travel_readSizeIP (base word : Address) (s : Machine) :
    Travel s (readSizeIPState base word s) := by
  unfold readSizeIPState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_takePort (base v10 : Address) (s : Machine) :
    Travel s (takePortState base v10 s) := by
  unfold takePortState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_takeAction (base v10 : Address) (s : Machine) :
    Travel s (takeActionState base v10 s) := by
  unfold takeActionState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_versions (base : Address) (s : Machine) :
    Travel s (versionsState base s) := by
  unfold versionsState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_ipStart (base v20 : Address) (s : Machine) :
    Travel s (ipStartState base v20 s) := by
  unfold ipStartState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_readOffset (base word : Address) (s : Machine) :
    Travel s (readOffsetState base word s) := by
  unfold readOffsetState
  exact (Travel.advance _ _ _ _ (by decide))

end Discv5.OnPong.RISCV64
