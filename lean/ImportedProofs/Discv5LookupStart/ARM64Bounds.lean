import ImportedProofs.Discv5LookupStart.Under
import ImportedProofs.Discv5LookupStart.ARM64Recover
namespace Discv5.LookupStart.ARM64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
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

theorem Handoff.insert_stack (h : Handoff l code s u dest stop) (o : Start l i book d code initial)
    (hit : (CandidateInsert.ARM64.stack u).Contains q) :
    Below l q := by
  obtain ⟨low,_,hi⟩ := h.bounds o
  change (u.sp-192#64).toNat ≤ q.toNat ∧ q.toNat < (u.sp-192#64).toNat + 192 at hit
  rw [BitVec.toNat_sub_of_le (by change 192 ≤ u.sp.toNat; omega),show (192#64).toNat = 192 by rfl] at hit
  unfold Below
  omega

end Discv5.LookupStart.ARM64
