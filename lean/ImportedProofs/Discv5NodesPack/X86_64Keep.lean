import Equal.Discv5NodesSendX86_64
import ImportedProofs.Discv5NodesPack.Message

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

variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {v : Cpu} {e : Trace}

theorem retains_pack (h : Interface auth r c initial) (run : Execution c initial e v) :
    NodesPack.Stable l (byteView initial.mem) (byteView v.mem) := by
  obtain ⟨m,z,here,child,body,same⟩ := (decompose h run).reply
  obtain ⟨_,_,_,_,_,first⟩ := h.replyStep here
  obtain ⟨u,w,path⟩ := (Reply.X86_64.decompose child.env body).1
  have o := child.env.origin
  have second := o.retains (o.enter child.env.finish) path.finish
  have third := (SendMessage.X86_64.private_frame path.entry.call path.send).2
  intro q hit
  rw [same,path.memory]
  exact (third q hit).trans ((second.retained q hit).trans (first.retained q hit))

end Discv5.NodesSend.X86_64
