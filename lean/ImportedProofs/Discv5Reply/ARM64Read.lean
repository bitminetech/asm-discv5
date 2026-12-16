import ImportedProofs.Discv5Reply.ARM64Shape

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

open Copy.ARM64 (readBytes)

theorem encoded {xs} (h : Args l r s) (g : Space l i r code)
    (input : readBytes s.mem (payload l).base r.payload.length = r.payload)
    (entry : MsgFinish.ARM64.Entry s) (run : MsgFinish.ARM64.Completed s t xs) :
    Crypto.HMACSHA256.EncodedByteList t.mem l.plaintext.base ⟨1304,l.messageOffset,i.plaintext⟩ := by
  rw [g.offset]
  have result := links.finish.reference s t xs entry run
  change Copy.ARM64.readBytes t.mem (MsgFinish.ARM64.destination s) (MsgFinish.ARM64.output s).size =
    MsgFinish.ARM64.encoded s at result
  rw [MsgFinish.ARM64.encoded,MsgFinish.ARM64.readPayload,h.src,h.dst,h.kind,h.length,g.count,input] at result
  exact descriptor g.content result

end Discv5.Reply.ARM64
