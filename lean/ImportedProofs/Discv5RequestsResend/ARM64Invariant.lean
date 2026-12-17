import ImportedProofs.Discv5RequestsResend.ARM64Invoke
namespace Discv5.RequestsResend.ARM64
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

structure Selected (l : Layout) (i : Input) (a : Fin 32) (code : Address → Prop)
    (j : Fin 32) (m n : Arm64.Memory) : Prop where
  chosen : active l m a j.val = true
  round : Round l code a m n i j.val

theorem Selected.source {beforeMem : Arm64.Memory} (o : Start l i a code initial)
    (r : Selected l i a code j initial.mem beforeMem) :
    Space (selectSlot l j) (feed l initial.mem a i j.val) code ∧ Buffer (selectSlot l j) (feed l initial.mem a i j.val) j (wireAt initial.mem l j.val) beforeMem := by
  exact ⟨r.round.scan.space.selected j,r.round.scan.buffer o.counts r.chosen⟩

def Inv (l : Layout) (i : Input) (a : Fin 32) (code : Address → Prop) (initial : State) : Phase → State → Prop
  | .entry, s => s = initial
  | .inspect pos, s =>
      Searching l a code initial pos (sitePC initial.pc (loopSite pos)) s ∧
      Round l code a initial.mem s.mem i pos
  | .test j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 18) s ∧
      Round l code a initial.mem s.mem i j.val
  | .node j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 21) s ∧
      Round l code a initial.mem s.mem i j.val
  | .nodeResult j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 25) s ∧
      Round l code a initial.mem s.mem i j.val ∧
      s.readReg64 .x0 = (pair initial.mem l j a 0)
  | .endpoint j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 26) s ∧
      Round l code a initial.mem s.mem i j.val
  | .endpointResult j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 30) s ∧
      Round l code a initial.mem s.mem i j.val ∧
      s.readReg64 .x0 = (pair initial.mem l j a 72)
  | .ready j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 31) s ∧
      Selected l i a code j initial.mem s.mem
  | .formatted j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 34) s ∧
      Payload (selectSlot l j) ((issue l initial.mem a i j).input) s.mem ∧
      ∃ r, Selected l i a code j initial.mem r ∧
        Reply.Stable (selectSlot l j) r s.mem ∧ Preserved (selectSlot l j) code r s.mem
  | .sent j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 38) s ∧ s.readReg64 .x0 = l.nonce.base ∧
      ∃ r, Selected l i a code j initial.mem r ∧
        Sent (selectSlot l j) ((issue l initial.mem a i j).input) code r s.mem
  | .stored j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 42) s ∧
      ∃ r u, Selected l i a code j initial.mem r ∧
        Deposited (selectSlot l j) ((issue l initial.mem a i j).input) j code r u s.mem
  | .next j, s =>
      Pinned l a code initial j.val (sitePC initial.pc 45) s ∧
      Round l code a initial.mem s.mem i (j.val+1)
  | .done, s => ResultState l i a code initial s


end Discv5.RequestsResend.ARM64
