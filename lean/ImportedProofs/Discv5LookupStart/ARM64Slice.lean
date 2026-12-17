import ImportedProofs.Discv5LookupStart.ARM64Zero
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

open SendMessage (Word)
variable {dst fromAddr : Word}

structure Slice (l : Layout) (dst fromAddr : Word) (n : Nat) (s : State) : Prop where
  aligned : s.sp.toNat % 16 = 0
  live : s.status = .Running
  ptr : Copy.ARM64.destination s = dst
  src : Copy.ARM64.source s = fromAddr
  length : Copy.ARM64.size s = n

namespace Slice
variable (h : Slice l dst fromAddr n s) (move : Transfer l dst fromAddr n) (g : Space l d code)
include h

include g move in
theorem enter (m : CopyMapping s code) :
    Copy.ARM64.Entry s := by
  have src : Region.Valid ⟨Copy.ARM64.source s,Copy.ARM64.size s⟩ := by
    rw [h.src,h.length]; exact move.input
  have dst : Region.Valid ⟨Copy.ARM64.destination s,Copy.ARM64.size s⟩ := by
    rw [h.ptr,h.length]; exact move.output.1
  refine ⟨⟨⟨m.loaded,h.live,m.external⟩,rfl,m.write,m.read,?_,?_⟩,m.valid,src,dst,h.aligned,m.aligned,m.resume⟩
  · intro q codeHit hit
    have inside := MsgFinish.ARM64.within_implies_contains dst hit
    rw [h.ptr,h.length] at inside
    exact move.text g m.text q (MsgFinish.ARM64.within_implies_contains m.valid codeHit) inside
  · intro q read hit
    have inside := MsgFinish.ARM64.within_implies_contains dst hit
    have source := MsgFinish.ARM64.within_implies_contains src read
    rw [h.ptr,h.length] at inside
    rw [h.src,h.length] at source
    exact move.apart q ⟨source,inside⟩

include move in
theorem effect {xs} (entry : Copy.ARM64.Entry s)
    (run : Copy.ARM64.Completed s t xs) :
    Copied l code dst fromAddr n s.mem t.mem := by
  have safe := ARM64.discv5_copy.equal.memorySafety s t xs entry run
  have written := ARM64.discv5_copy.equal.reference s t xs entry run
  rw [h.ptr,h.src,h.length] at written
  refine ⟨written.2,?_⟩
  intro q _ miss
  apply Crypto.ARM64.Imported.read8_of_cell
  apply safe.2.1
  rw [h.ptr,h.length]
  exact fun hit => miss (MsgFinish.ARM64.within_implies_contains
    (region := ⟨dst,n⟩) move.output.1 hit)

end Slice

end Discv5.LookupStart.ARM64
