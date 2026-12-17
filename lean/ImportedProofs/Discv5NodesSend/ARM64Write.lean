import ImportedProofs.Discv5NodesSend.ARM64Effect
import ImportedProofs.Discv5NodesSend.Piece

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

variable {a b : Id}

theorem read_after_write (h : Slice l code a b)
    (written : t.mem = s.mem.writeBytes (atField l a.length) b) :
    ∀ j (hj : j < b.length),
      t.mem.read8 (atField l a.length + BitVec.ofNat 64 j) = b[j] := by
  have data := Copy.ARM64.read_written s.mem (atField l a.length) b h.length
  rw [← written] at data
  intro j hj
  rw [← Reply.read_index _ _ _ _ hj]
  exact List.getElem_of_eq data (by rwa [Copy.ARM64.readBytes_length])

end Discv5.NodesSend.ARM64
