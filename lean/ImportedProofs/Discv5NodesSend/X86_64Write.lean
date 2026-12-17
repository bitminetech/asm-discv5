import ImportedProofs.Discv5NodesSend.X86_64Effect
import ImportedProofs.Discv5NodesSend.Piece

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {a b : Id}

theorem read_after_write (h : Slice l code a b)
    (written : t.mem = RLPBytes.X86_64.writeBytes s.mem (atField l a.length) b) :
    ∀ j (hj : j < b.length),
      (byteView t.mem).read8 (atField l a.length + BitVec.ofNat 64 j) = b[j] := by
  have data := ReqidOut.X86_64.read_encoded s.mem (atField l a.length) b h.length
  rw [← written,RLPBytes.X86_64.readBytes,Reply.X86_64.bytes_view] at data
  intro j hj
  rw [← Reply.read_index _ _ _ _ hj]
  exact List.getElem_of_eq data (by rwa [Copy.ARM64.readBytes_length])

end Discv5.NodesSend.X86_64
