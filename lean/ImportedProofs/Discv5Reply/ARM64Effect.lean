import ImportedProofs.Discv5Reply.Frame
import ImportedProofs.Discv5Reply.ARM64Map

namespace Discv5.Reply.ARM64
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


theorem finish_effect {xs} (h : Args l r s) (g : Space l i r code)
    (entry : MsgFinish.ARM64.Entry s) (run : MsgFinish.ARM64.Completed s t xs) :
    PartialFrame l code s.mem t.mem := by
  have safe := links.finish.memorySafety s t xs entry run
  intro q _ st free
  have away {b} (hit : (MsgFinish.ARM64.output s).Contains b) : l.plaintext.Contains b :=
    g.prefixBytes.2 b ((h.write g b).mp hit)
  apply Crypto.ARM64.Imported.read8_of_cell
  exact safe.2.1 q (fun e => free (away e)) (fun e => st (h.stack_in g e))

end Discv5.Reply.ARM64
