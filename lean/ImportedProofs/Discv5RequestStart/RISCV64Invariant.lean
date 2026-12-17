import ImportedProofs.Discv5RequestStart.RISCV64Invoke
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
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

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

structure Selected (l : Layout) (i : Input) (a : Args) (code : Address → Prop)
    (j : Fin 32) (m b n : Arm64.Memory) : Prop where
  chosen : vacant l m = some j.val
  installed : Installed l code j a i b n

theorem Selected.source {beforeMem : Arm64.Memory} (o : Start p base l i a code initial)
    (r : Selected l i a code j (ramView p initial) (ramView p (boot p base initial l a)) beforeMem) :
    Space (selectSlot l j) i code ∧ Buffer (selectSlot l j) i j (message l a (ramView p initial)) beforeMem := by
  have before := o.origin
  have data := r.installed.buffer o.space o.data.ok before.data before.peer
  rw [before.wire] at data
  exact ⟨o.space.selected j,data⟩

def Inv (p : Placement) (base : Address) (l : Layout) (i : Input) (a : Args) (code : Address → Prop) (initial : Machine) : Phase → Machine → Prop
  | .entry, s => s = initial
  | .inspect pos, s =>
      Searching p base l a code initial pos (sitePC base (loopSite pos)) s ∧
      (ramView p s) = (ramView p (boot p base initial l a))
  | .busy j, s =>
      Searching p base l a code initial j.val (sitePC base 26) s ∧
      (ramView p s) = (ramView p (boot p base initial l a))
  | .free j, s =>
      Pinned p base l a code initial j.val (sitePC base 31) s ∧
      vacant l (ramView p initial) = some j.val ∧
      (ramView p s) = (ramView p (boot p base initial l a))
  | .clear j, s =>
      Pinned p base l a code initial j.val (sitePC base 34) s ∧
      vacant l (ramView p initial) = some j.val ∧
      Cleared l code j (ramView p (boot p base initial l a)) (ramView p s)
  | .copied j, s =>
      Pinned p base l a code initial j.val (sitePC base 38) s ∧
      vacant l (ramView p initial) = some j.val ∧
      Prepared l code j a.node (ramView p (boot p base initial l a)) (ramView p s)
  | .ready j, s =>
      Pinned p base l a code initial j.val (sitePC base 57) s ∧
      Selected l i a code j (ramView p initial) (ramView p (boot p base initial l a)) (ramView p s)
  | .formatted j, s =>
      Pinned p base l a code initial j.val (sitePC base 60) s ∧
      Payload (selectSlot l j) (packet l a i (ramView p initial)) (ramView p s) ∧
      ∃ r, Selected l i a code j (ramView p initial) (ramView p (boot p base initial l a)) r ∧
        Reply.Stable (selectSlot l j) r (ramView p s) ∧ Preserved (selectSlot l j) code r (ramView p s)
  | .sent j, s =>
      Pinned p base l a code initial j.val (sitePC base 64) s ∧ s.regs.get? .x10 = some l.nonce.base ∧
      ∃ r, Selected l i a code j (ramView p initial) (ramView p (boot p base initial l a)) r ∧
        Sent (selectSlot l j) (packet l a i (ramView p initial)) code r (ramView p s)
  | .stored j, s =>
      Pinned p base l a code initial j.val (sitePC base 68) s ∧
      ∃ r u, Selected l i a code j (ramView p initial) (ramView p (boot p base initial l a)) r ∧
        Deposited (selectSlot l j) (packet l a i (ramView p initial)) j code r u (ramView p s)
  | .done, s => ResultState l i a code p initial s


end Discv5.RequestStart.RISCV64
