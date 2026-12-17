import ImportedProofs.Discv5OnFindNode.Patch
import ImportedProofs.Discv5OnFindNode.ARM64Travel
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open SendMessage (Within)
open Crypto.Baseline (Region)

theorem edit (o : Start l i d code initial) (w : Word) (next : Address)
    (area : Within (Region.mk q 8) (temporary l))
    {before : Address} (h : Pinned l code initial before s) :
    Patch l code q w s.mem (putWord s next q w).mem ∧
    Pinned l code initial next (putWord s next q w) := by
  have patch : Patch l code q w s.mem (putWord s next q w).mem := by
    constructor
    · exact Bucket.ARM64.read64_write64 _ _ _
    · intro z _ miss
      apply Crypto.ARM64.Imported.read8_of_cell
      apply Bucket.ARM64.write64_outside s.mem q z w
      rintro ⟨j,hj,rfl⟩
      exact miss (in_word area.1 hj)
  have keep := patch.hold o.envelope o.before.valid area
  exact ⟨patch,⟨rfl,h.sp,h.work,h.fixed,h.live,
    fun z hit => (keep z hit).trans (h.frame z hit)⟩⟩

end Discv5.OnFindNode.ARM64
