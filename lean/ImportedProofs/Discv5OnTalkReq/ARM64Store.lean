import ImportedProofs.Discv5OnTalkReq.Keep
import ImportedProofs.Discv5OnTalkReq.ARM64Back

namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : State}

def second (base : Address) (t : State) := replyCall base (appended base t)

theorem stored (base : Address) (out : t.readReg64 .x0 = OnTalkReq.destination l id) :
    Appended l code id t.mem (appended base t).mem := by
  change Appended l code id t.mem (t.mem.write8 (t.readReg64 .x0) 128)
  rw [out]
  constructor
  · simp [Memory.read8,Memory.write8]
  · intro q _ ne
    simp [Memory.read8,Memory.write8,ne]

theorem Start.retains {xs} (o : Start l i id code initial) (entry : ReqidOut.ARM64.Entry (first initial))
    (run : ReqidOut.ARM64.Completed (first initial) t xs) :
    KeptBytes l i id code initial.mem (pushed initial 6).mem (second initial.pc t).mem := by
  obtain ⟨out,bytes⟩ := finish_bytes o.args entry run
  have frame := finish_effect o.args o.space entry run
  refine retained o.space o.input o.save called_frame frame
    (stored initial.pc out) ?_ bytes
  exact fun _ _ _ => rfl

end Discv5.OnTalkReq.ARM64
