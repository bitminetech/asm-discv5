import ImportedProofs.Discv5RequestsResend.RISCV64Invoke
noncomputable section

namespace Discv5.RequestsResend.RISCV64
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

structure Selected (l : Layout) (i : Input) (a : Fin 32) (code : Address → Prop)
    (j : Fin 32) (m n : Arm64.Memory) : Prop where
  chosen : active l m a j.val = true
  round : Round l code a m n i j.val

theorem Selected.source {beforeMem : Arm64.Memory} (o : Start p base l i a code initial)
    (r : Selected l i a code j (ramView p initial) beforeMem) :
    Space (selectSlot l j) (feed l (ramView p initial) a i j.val) code ∧ Buffer (selectSlot l j) (feed l (ramView p initial) a i j.val) j (wireAt (ramView p initial) l j.val) beforeMem := by
  exact ⟨r.round.scan.space.selected j,r.round.scan.buffer o.counts r.chosen⟩

def Inv (p : Placement) (base : Address) (l : Layout) (i : Input) (a : Fin 32) (code : Address → Prop) (initial : Machine) : Phase → Machine → Prop
  | .entry, s => s = initial
  | .inspect pos, s =>
      Searching p base l a code initial pos (sitePC base (loopSite pos)) s ∧
      Round l code a (ramView p initial) (ramView p s) i pos
  | .test j, s =>
      Pinned p base l a code initial j.val (sitePC base 22) s ∧
      Round l code a (ramView p initial) (ramView p s) i j.val
  | .node j, s =>
      Pinned p base l a code initial j.val (sitePC base 25) s ∧
      Round l code a (ramView p initial) (ramView p s) i j.val
  | .nodeResult j, s =>
      Pinned p base l a code initial j.val (sitePC base 29) s ∧
      Round l code a (ramView p initial) (ramView p s) i j.val ∧
      s.regs.get? .x10 = some (pair (ramView p initial) l j a 0)
  | .endpoint j, s =>
      Pinned p base l a code initial j.val (sitePC base 30) s ∧
      Round l code a (ramView p initial) (ramView p s) i j.val
  | .endpointResult j, s =>
      Pinned p base l a code initial j.val (sitePC base 34) s ∧
      Round l code a (ramView p initial) (ramView p s) i j.val ∧
      s.regs.get? .x10 = some (pair (ramView p initial) l j a 72)
  | .ready j, s =>
      Pinned p base l a code initial j.val (sitePC base 35) s ∧
      Selected l i a code j (ramView p initial) (ramView p s)
  | .formatted j, s =>
      Pinned p base l a code initial j.val (sitePC base 38) s ∧
      Payload (selectSlot l j) ((issue l (ramView p initial) a i j).input) (ramView p s) ∧
      ∃ r, Selected l i a code j (ramView p initial) r ∧
        Reply.Stable (selectSlot l j) r (ramView p s) ∧ Preserved (selectSlot l j) code r (ramView p s)
  | .sent j, s =>
      Pinned p base l a code initial j.val (sitePC base 42) s ∧ s.regs.get? .x10 = some l.nonce.base ∧
      ∃ r, Selected l i a code j (ramView p initial) r ∧
        Sent (selectSlot l j) ((issue l (ramView p initial) a i j).input) code r (ramView p s)
  | .stored j, s =>
      Pinned p base l a code initial j.val (sitePC base 46) s ∧
      ∃ r u, Selected l i a code j (ramView p initial) r ∧
        Deposited (selectSlot l j) ((issue l (ramView p initial) a i j).input) j code r u (ramView p s)
  | .next j, s =>
      Pinned p base l a code initial j.val (sitePC base 49) s ∧
      Round l code a (ramView p initial) (ramView p s) i (j.val+1)
  | .done, s => ResultState l i a code p initial s


end Discv5.RequestsResend.RISCV64
