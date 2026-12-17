import ImportedProofs.Discv5OnNodes.RISCV64FrameB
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

theorem travel_lookupBase (base v6 v5 : Address) (s : Machine) :
    Travel s (lookupBaseState base v6 v5 s) := by
  unfold lookupBaseState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))))

theorem travel_activeLookup (base word : Address) (s : Machine) :
    Travel s (activeLookupState base word s) := by
  unfold activeLookupState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_keepLookup (base v5 : Address) (s : Machine) :
    Travel s (keepLookupState base v5 s) := by
  unfold keepLookupState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_makeHeader (base v26 : Address) (s : Machine) :
    Travel s (makeHeaderState base v26 s) := by
  unfold makeHeaderState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide))))

theorem travel_readOffset (base word : Address) (s : Machine) :
    Travel s (readOffsetState base word s) := by
  unfold readOffsetState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_origin (base v20 v5 v22 : Address) (s : Machine) :
    Travel s (originState base v20 v5 v22 s) := by
  unfold originState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide))))

theorem travel_readSpan (base word : Address) (s : Machine) :
    Travel s (readSpanState base word s) := by
  unfold readSpanState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_getLimit (base v19 v18 : Address) (s : Machine) :
    Travel s (getLimitState base v19 v18 s) := by
  unfold getLimitState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))

theorem travel_getChild (base v18 v20 : Address) (s : Machine) :
    Travel s (getChildState base v18 v20 s) := by
  unfold getChildState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))

end Discv5.OnNodes.RISCV64
