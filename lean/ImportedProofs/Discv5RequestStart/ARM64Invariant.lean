import ImportedProofs.Discv5RequestStart.ARM64Invoke
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

structure Selected (l : Layout) (i : Input) (a : Args) (code : Address → Prop)
    (j : Fin 32) (m b n : Arm64.Memory) : Prop where
  chosen : vacant l m = some j.val
  installed : Installed l code j a i b n

theorem Selected.source {beforeMem : Arm64.Memory} (o : Start l i a code initial)
    (r : Selected l i a code j initial.mem (boot initial l).mem beforeMem) :
    Space (selectSlot l j) i code ∧ Buffer (selectSlot l j) i j (message l a initial.mem) beforeMem := by
  have before := o.origin
  have data := r.installed.buffer o.space o.data.ok before.data before.peer
  rw [before.wire] at data
  exact ⟨o.space.selected j,data⟩

def Inv (l : Layout) (i : Input) (a : Args) (code : Address → Prop) (initial : State) : Phase → State → Prop
  | .entry, s => s = initial
  | .inspect pos, s =>
      Searching l a code initial pos (sitePC initial.pc (loopSite pos)) s ∧
      s.mem = (boot initial l).mem
  | .busy j, s =>
      Searching l a code initial j.val (sitePC initial.pc 21) s ∧
      s.mem = (boot initial l).mem
  | .free j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 26) s ∧
      vacant l initial.mem = some j.val ∧
      s.mem = (boot initial l).mem
  | .clear j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 29) s ∧
      vacant l initial.mem = some j.val ∧
      Cleared l code j (boot initial l).mem s.mem
  | .copied j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 33) s ∧
      vacant l initial.mem = some j.val ∧
      Prepared l code j a.node (boot initial l).mem s.mem
  | .ready j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 52) s ∧
      Selected l i a code j initial.mem (boot initial l).mem s.mem
  | .formatted j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 55) s ∧
      Payload (selectSlot l j) (packet l a i initial.mem) s.mem ∧
      ∃ r, Selected l i a code j initial.mem (boot initial l).mem r ∧
        Reply.Stable (selectSlot l j) r s.mem ∧ Preserved (selectSlot l j) code r s.mem
  | .sent j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 59) s ∧ s.readReg64 .x0 = l.nonce.base ∧
      ∃ r, Selected l i a code j initial.mem (boot initial l).mem r ∧
        Sent (selectSlot l j) (packet l a i initial.mem) code r s.mem
  | .stored j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 63) s ∧
      ∃ r u, Selected l i a code j initial.mem (boot initial l).mem r ∧
        Deposited (selectSlot l j) (packet l a i initial.mem) j code r u s.mem
  | .done, s => ResultState l i a code initial s


end Discv5.RequestStart.ARM64
