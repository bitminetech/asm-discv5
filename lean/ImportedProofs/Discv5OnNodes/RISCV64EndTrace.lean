import ImportedProofs.Discv5OnNodes.RISCV64AnswerRelease
import ImportedProofs.Discv5OnNodes.HandoffKeys
import ImportedProofs.Discv5OnNodes.RISCV64Choices
import ImportedProofs.Discv5OnNodes.RISCV64Source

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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

structure EndData (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other)
    (s s' u u' : Machine) : Prop where
  state : EndState l i d d' (reader p s) (reader p s') (ramView p s) (ramView p s')
  used : (ramView p s).read64 (l.actions.base+16) = (ramView p s').read64 (l.actions.base+16)
  choices : RequestEnd.RISCV64.Choices (c.retire s u) (c'.retire s' u')

theorem retire_trace (same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .request_end) (sitePC base 110))
    (h' : Handoff p base l code other s' u' (childPC base .request_end) (sitePC base 110))
    (prior : Context l i d code p initial .retire s)
    (prior' : Context l i d' code p other .retire s')
    (data : EndData c c' s s' u u')
    {ys ys' : List RequestEnd.RISCV64.Event}
    (en : RequestEnd.RISCV64.Boundary (c.retire s u))
    (en' : RequestEnd.RISCV64.Boundary (c'.retire s' u'))
    (run : RequestEnd.RISCV64.Execution (c.retire s u) ys t)
    (run' : RequestEnd.RISCV64.Execution (c'.retire s' u') ys' t') :
    ys = ys' ∧ RequestEnd.AnswerReleases l (closing l i d (reader p s) (ramView p s))
      (closing l i d' (reader p s') (ramView p s')) (borrow l code)
      (directory l (closing l i d (reader p s) (ramView p s)) d (ramView p s))
      (directory l (closing l i d' (reader p s') (ramView p s')) d' (ramView p s'))
      (ramView p u) (ramView p u') (queued l d (ramView p s)) (queued l d' (ramView p s'))
      (ramView p t) (ramView p t') := by
  have pub : RequestEnd.RISCV64.AnswerPublic (c.retire s u) (c'.retire s' u') :=
    ⟨by rw [stackPointer,stackPointer,h.sp,h'.sp],
    data.state.keys prior.1 prior'.1,same.capacity,congrArg BitVec.toNat data.used,data.choices⟩
  exact ⟨RequestEnd.RISCV64.answer_trace pub en.env en'.env run run',
    RequestEnd.RISCV64.answer_release pub en.env en'.env run run'⟩

end Discv5.OnNodes.RISCV64
