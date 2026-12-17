import ImportedProofs.Discv5OnFindNode.Patch
import ImportedProofs.Discv5OnFindNode.X86_64Travel
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open SendMessage (Within)
open Crypto.Baseline (Region)

theorem edit (o : Start l i d code initial) (w : Word) (next : Address)
    (area : Within (Region.mk q 8) (temporary l))
    {before : Address} (h : Pinned l code initial before s) :
    Patch l code q w (byteView s.mem) (byteView (putWord s next q w).mem) ∧
    Pinned l code initial next (putWord s next q w) := by
  have patch : Patch l code q w (byteView s.mem) (byteView (putWord s next q w).mem) := by
    constructor
    · rw [← byteView_read64]
      exact Bucket.X86_64.read_write_word _ _ _
    · intro z _ miss
      apply Bucket.X86_64.writeN_outside s.mem q z w 8
      intro j hj eq
      subst z
      exact miss (in_word area.1 hj)
  have keep := patch.hold o.envelope o.before.valid area
  exact ⟨patch,⟨rfl,h.sp,h.work,h.fixed,h.live,
    fun z hit => (keep z (hit.imp_right And.left)).trans (h.frame z hit)⟩⟩

end Discv5.OnFindNode.X86_64
