import ImportedProofs.Discv5HandleMessage.Ranges
import ImportedProofs.Discv5HandleMessage.ARM64ParserResult
import ImportedProofs.Discv5OnPong.ARM64CopyPost

namespace Discv5.HandleMessage.ARM64
open OnPong.ARM64 (CopyArgs CopyMapping)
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

variable {l : Layout} {code : Address → Prop} {dst fromAddr : Word} {n : Nat}
variable {u t : State}

variable (h : CopyArgs dst fromAddr n u) (mv : Ranges l dst fromAddr n)
    (free : ∀ q, code q → ¬l.scratch.Contains q)
include h

include mv free in
theorem copy_entry (live : u.status = .Running) (aligned : u.sp.toNat % 16 = 0)
    (m : CopyMapping u code) :
    Copy.ARM64.Entry u := by
  have src : Region.Valid ⟨Copy.ARM64.source u,Copy.ARM64.size u⟩ := by
    rw [h.src,h.length]; exact mv.input.1
  have dst : Region.Valid ⟨Copy.ARM64.destination u,Copy.ARM64.size u⟩ := by
    rw [h.ptr,h.length]; exact mv.output.1
  refine ⟨⟨⟨m.loaded,live,m.external⟩,rfl,m.write,m.read,?_,?_⟩,m.valid,src,dst,aligned,m.aligned,m.resume⟩
  · intro q codeHit hit
    have inside := MsgFinish.ARM64.within_implies_contains dst hit
    rw [h.ptr,h.length] at inside
    exact mv.text free m.text q (MsgFinish.ARM64.within_implies_contains m.valid codeHit) inside
  · intro q read hit
    have inside := MsgFinish.ARM64.within_implies_contains dst hit
    have source := MsgFinish.ARM64.within_implies_contains src read
    rw [h.ptr,h.length] at inside
    rw [h.src,h.length] at source
    exact mv.separate q ⟨source,inside⟩

theorem copy_progress (entry : Copy.ARM64.Entry u) :
    ∃ t xs, Copy.ARM64.Completed u t xs ∧ xs.length ≤ 7 * n + 4 := by
  obtain ⟨t,xs,run,_,_,limit,_⟩ := links.copy.termination u entry
  rw [h.length] at limit
  exact ⟨t,xs,run,by omega⟩

include mv in
theorem copy_effect {xs} (entry : Copy.ARM64.Entry u)
    (run : Copy.ARM64.Completed u t xs) :
    Copied l code dst fromAddr n u.mem t.mem := by
  have safe := links.copy.memorySafety u t xs entry run
  have written := links.copy.reference u t xs entry run
  rw [h.ptr,h.src,h.length] at written
  refine ⟨written.2,?_⟩
  intro q _ miss
  apply Crypto.ARM64.Imported.read8_of_cell
  apply safe.2.1
  rw [h.ptr,h.length]
  exact fun hit => miss (MsgFinish.ARM64.within_implies_contains
    (region := ⟨dst,n⟩) mv.output.1 hit)

end Discv5.HandleMessage.ARM64
