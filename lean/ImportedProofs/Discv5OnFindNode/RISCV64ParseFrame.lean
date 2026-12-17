import ImportedProofs.Discv5OnFindNode.RISCV64Travel
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

theorem travel_msg_fieldResult (base answer : Address) (s : Machine) :
    Travel s (msg_fieldResultState base answer s) := by
  unfold msg_fieldResultState
  exact (Travel.branch _ _)

theorem travel_readKind (base v10 word : Address) (s : Machine) :
    Travel s (readKindState base v10 word s) := by
  unfold readKindState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))

theorem travel_kind (base : Address) (v : Address) (s : Machine) :
    Travel s (kindState base v s) := by
  unfold kindState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_listOrigin (base v26 word : Address) (s : Machine) :
    Travel s (listOriginState base v26 word s) := by
  unfold listOriginState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide))))))

theorem travel_listBounds (base v9 v25 word : Address) (s : Machine) :
    Travel s (listBoundsState base v9 v25 word s) := by
  unfold listBoundsState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))))))

theorem travel_items (base pos endAt : Address) (s : Machine) :
    Travel s (itemsState base pos endAt s) := by
  unfold itemsState
  exact (Travel.branch _ _)

theorem travel_itemAddress (base v18 v25 word : Address) (s : Machine) :
    Travel s (itemAddressState base v18 v25 word s) := by
  unfold itemAddressState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))))

end Discv5.OnFindNode.RISCV64
