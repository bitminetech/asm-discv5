import Equal.Discv5NodesSendARM64
import ImportedProofs.Discv5NodesPack.Message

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

variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {v : State} {e : Trace}

theorem retains_pack (h : Interface r c initial) (run : Execution c initial e v) :
    NodesPack.Stable l initial.mem v.mem := by
  obtain ⟨m,z,here,child,body,same⟩ := (decompose h run).reply
  obtain ⟨_,_,_,_,_,first⟩ := h.replyStep here
  obtain ⟨u,w,path⟩ := (Reply.ARM64.decompose child.env body).1
  have o := child.env.origin
  have second := o.retains (o.enter child.env.finish) path.finish
  have third := (SendMessage.ARM64.private_frame path.entry.call path.send).2
  intro q hit
  rw [same,path.memory]
  exact (third q hit).trans ((second.retained q hit).trans (first.retained q hit))

end Discv5.NodesSend.ARM64
