import ImportedProofs.Discv5LookupStart.Under
import ImportedProofs.Discv5RequestEnd.ARM64Recover
namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : State} {dest stop : Address}

theorem Handoff.bounds (h : Handoff l code s u dest stop) (o : Start l i book d code initial) :
    u.sp.toNat = l.sp.toNat + 192 ∧ u.sp.toNat % 16 = 0 ∧
    (top l).toNat = u.sp.toNat + 0 := by
  have loc : u.sp = top l := h.sp
  have hi := o.envelope.top_nat
  have low := o.space.valid.stackAlign
  unfold upper LookupAdvance.outer Layout.linkBytes at hi
  unfold Layout.linkBytes at low
  rw [o.arch] at hi low
  change l.sp.toNat % 16 = 0 at low
  change (top l).toNat = l.sp.toNat + 96 + 0 + 96 at hi
  rw [loc]
  omega

end Discv5.RequestEnd.ARM64
