import ImportedProofs.Discv5Reply.Frame
import ImportedProofs.Discv5Reply.X86_64Map

namespace Discv5.Reply.X86_64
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


theorem finish_effect {xs} (h : Args l r s) (g : Space l i r code)
    (entry : MsgFinish.X86_64.Entry auth s) (run : MsgFinish.X86_64.Completed s t xs) :
    PartialFrame l code (byteView s.mem) (byteView t.mem) := by
  have safe := links.finish.memorySafety auth s t xs entry run
  intro q _ st free
  have away {b} (hit : (MsgFinish.X86_64.output s).Contains b) : l.plaintext.Contains b :=
    g.prefixBytes.2 b ((h.write g b).mp hit)
  exact safe.2 q (fun e => free (away e)) (fun e => st (h.stack_in g e))

end Discv5.Reply.X86_64
