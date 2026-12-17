import ImportedProofs.Discv5OnNodes.ARM64AnswerRelease
import ImportedProofs.Discv5OnNodes.HandoffKeys
import ImportedProofs.Discv5OnNodes.ARM64Choices
import ImportedProofs.Discv5OnNodes.ARM64Source

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i d' code other}

structure EndData (c : Driver l i d code initial)
    (c' : Driver l i d' code other)
    (s s' u u' : State) : Prop where
  state : EndState l i d d' (reader s) (reader s') s.mem s'.mem
  used : s.mem.read64 (l.actions.base+16) = s'.mem.read64 (l.actions.base+16)
  choices : RequestEnd.ARM64.Choices (c.retire s u) (c'.retire s' u')

theorem retire_trace (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .request_end) (sitePC initial.pc 107))
    (h' : Handoff l code other s' u' (childPC other.pc .request_end) (sitePC other.pc 107))
    (prior : Context l i d code initial .retire s)
    (prior' : Context l i d' code other .retire s')
    (data : EndData c c' s s' u u')
    {ys ys' : List RequestEnd.ARM64.Event}
    (en : RequestEnd.ARM64.Boundary (c.retire s u))
    (en' : RequestEnd.ARM64.Boundary (c'.retire s' u'))
    (run : RequestEnd.ARM64.Execution (c.retire s u) ys t)
    (run' : RequestEnd.ARM64.Execution (c'.retire s' u') ys' t') :
    ys = ys' ∧ RequestEnd.AnswerReleases l (closing l i d (reader s) s.mem)
      (closing l i d' (reader s') s'.mem) (borrow l code)
      (directory l (closing l i d (reader s) s.mem) d s.mem)
      (directory l (closing l i d' (reader s') s'.mem) d' s'.mem)
      u.mem u'.mem (queued l d s.mem) (queued l d' s'.mem)
      t.mem t'.mem := by
  have pub : RequestEnd.ARM64.AnswerPublic (c.retire s u) (c'.retire s' u') :=
    ⟨(h.pc.trans ((congrArg (fun p => childPC p .request_end) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
    data.state.keys prior.1 prior'.1,same.capacity,congrArg BitVec.toNat data.used,data.choices⟩
  exact ⟨RequestEnd.ARM64.answer_trace pub en.env en'.env run run',
    RequestEnd.ARM64.answer_release pub en.env en'.env run run'⟩

end Discv5.OnNodes.ARM64
