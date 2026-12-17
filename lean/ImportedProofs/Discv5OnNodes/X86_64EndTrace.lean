import ImportedProofs.Discv5OnNodes.X86_64AnswerRelease
import ImportedProofs.Discv5OnNodes.HandoffKeys
import ImportedProofs.Discv5OnNodes.X86_64Choices
import ImportedProofs.Discv5OnNodes.X86_64Source

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

structure EndData (c : Driver l i d code initial)
    (c' : Driver l i d' code other)
    (s s' u u' : Cpu) : Prop where
  state : EndState l i d d' (reader s) (reader s') (byteView s.mem) (byteView s'.mem)
  used : (byteView s.mem).read64 (l.actions.base+16) = (byteView s'.mem).read64 (l.actions.base+16)
  choices : RequestEnd.X86_64.Choices (c.retire s u) (c'.retire s' u')

theorem retire_trace (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .request_end) (sitePC initial.rip 91))
    (h' : Handoff l code other s' u' (childPC other.rip .request_end) (sitePC other.rip 91))
    (prior : Context l i d code initial .retire s)
    (prior' : Context l i d' code other .retire s')
    (data : EndData c c' s s' u u')
    {ys ys' : List RequestEnd.X86_64.Event}
    (en : RequestEnd.X86_64.Boundary auth (c.retire s u))
    (en' : RequestEnd.X86_64.Boundary auth (c'.retire s' u'))
    (run : RequestEnd.X86_64.Execution (c.retire s u) ys t)
    (run' : RequestEnd.X86_64.Execution (c'.retire s' u') ys' t') :
    ys = ys' ∧ RequestEnd.AnswerReleases l (closing l i d (reader s) (byteView s.mem))
      (closing l i d' (reader s') (byteView s'.mem)) (borrow l code)
      (directory l (closing l i d (reader s) (byteView s.mem)) d (byteView s.mem))
      (directory l (closing l i d' (reader s') (byteView s'.mem)) d' (byteView s'.mem))
      (byteView u.mem) (byteView u'.mem) (queued l d (byteView s.mem)) (queued l d' (byteView s'.mem))
      (byteView t.mem) (byteView t'.mem) := by
  have pub : RequestEnd.X86_64.AnswerPublic (c.retire s u) (c'.retire s' u') :=
    ⟨(h.pc.trans ((congrArg (fun p => childPC p .request_end) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
    data.state.keys prior.1 prior'.1,same.capacity,congrArg BitVec.toNat data.used,data.choices⟩
  exact ⟨RequestEnd.X86_64.answer_trace pub en.env en'.env run run',
    RequestEnd.X86_64.answer_release pub en.env en'.env run run'⟩

end Discv5.OnNodes.X86_64
