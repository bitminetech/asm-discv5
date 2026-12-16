import ImportedProofs.Discv5SendMessage.RISCV64Retained
import ImportedProofs.Discv5SendMessage.RISCV64Return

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
set_option maxHeartbeats 660000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open PacketEncode.RISCV64 (fixedRegs)

theorem firstState_platform (p : Placement) (base : Address) (s : Machine) (l : Layout) :
    fixedRegs (firstState p base s l) = fixedRegs s := by
  unfold fixedRegs firstState flagged contextState
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact push_preserves p s base _ (by decide) (by decide) (by decide) 13

theorem sendIv_platform (s : Machine) (base state head : Address) :
    fixedRegs (sendIv s base state head) = fixedRegs s := by
  unfold fixedRegs sendIv called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendSource_platform (s : Machine) (base head state : Address) :
    fixedRegs (sendSource s base head state) = fixedRegs s := by
  unfold fixedRegs sendSource called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendFind_platform (s : Machine) (base work peer endpoint : Address) :
    fixedRegs (sendFind s base work peer endpoint) = fixedRegs s := by
  unfold fixedRegs sendFind called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem selectSlot_platform (base : Address) (l : Layout) (i : Input) (s : Machine) :
    fixedRegs (selectSlot base l i s) = fixedRegs s := by
  unfold fixedRegs selectSlot sessionBranch branchState saveSlot
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem updated_platform (p : Placement) (base : Address) (l : Layout) (i : Input) (j : Nat) (s : Machine) :
    fixedRegs (updated p base l i j s) = fixedRegs s := by
  unfold fixedRegs updated stampUpdate stampRaised sequenceUpdate sequenceRaised
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendCount_platform (s : Machine) (base head counter : Address) :
    fixedRegs (sendCount s base head counter) = fixedRegs s := by
  unfold fixedRegs sendCount called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendSuffix_platform (s : Machine) (base state head : Address) :
    fixedRegs (sendSuffix s base state head) = fixedRegs s := by
  unfold fixedRegs sendSuffix called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem matched_platform (base slot work : Address) (s : Machine) :
    fixedRegs (matched base slot work s) = fixedRegs s := by
  unfold fixedRegs matched branchState
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendNonce_platform (s : Machine) (base state head : Address) :
    fixedRegs (sendNonce s base state head) = fixedRegs s := by
  unfold fixedRegs sendNonce called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendKey_platform (s : Machine) (base state work : Address) :
    fixedRegs (sendKey s base state work) = fixedRegs s := by
  unfold fixedRegs sendKey called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem probeHeader_platform (p : Placement) (base work : Address) (s : Machine) :
    fixedRegs (probeHeader p base work s) = fixedRegs s := by
  unfold fixedRegs probeHeader
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendProbe_platform (s : Machine) (base state probePtr : Address) :
    fixedRegs (sendProbe s base state probePtr) = fixedRegs s := by
  unfold fixedRegs sendProbe called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem unmatched_platform (base work data : Address) (s : Machine) :
    fixedRegs (unmatched base work data s) = fixedRegs s := by
  unfold fixedRegs unmatched
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem encodeStart_platform (p : Placement) (base : Address) (l : Layout) (i : Input) (s : Machine) :
    fixedRegs (encodeStart p base l i s) = fixedRegs s := by
  unfold fixedRegs encodeStart sendEncode called outputHeader
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem statusBranch_platform (base status : Address) (s : Machine) :
    fixedRegs (statusBranch base status s) = fixedRegs s := by
  unfold fixedRegs statusBranch branchState
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]

theorem sendSend_platform (s : Machine) (base work endpoint : Address) :
    fixedRegs (sendSend s base work endpoint) = fixedRegs s := by
  unfold fixedRegs sendSend called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

end Discv5.SendMessage.RISCV64
