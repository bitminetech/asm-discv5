import ImportedProofs.Discv5Reply.X86_64Shape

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

open Copy.ARM64 (readBytes)

theorem bytes_view (s : Cpu) (q : Address) (n : Nat) :
    Copy.X86_64.readBytes s.mem q n = readBytes (byteView s.mem) q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Copy.X86_64.readBytes,readBytes,ih]
    rfl

theorem encoded {xs} (h : Args l r s) (g : Space l i r code)
    (input : readBytes (byteView s.mem) (payload l).base r.payload.length = r.payload)
    (entry : MsgFinish.X86_64.Entry auth s) (run : MsgFinish.X86_64.Completed s t xs) :
    Crypto.HMACSHA256.EncodedByteList (byteView t.mem) l.plaintext.base ⟨1304,l.messageOffset,i.plaintext⟩ := by
  rw [g.offset]
  have result := links.finish.reference auth s t xs entry run
  change Copy.X86_64.readBytes t.mem (MsgFinish.X86_64.destination s) (MsgFinish.X86_64.output s).size =
    MsgFinish.X86_64.encoded s at result
  rw [MsgFinish.X86_64.encoded,MsgFinish.X86_64.payload,bytes_view,bytes_view,h.src,h.dst,h.kind,h.length,g.count,input] at result
  exact descriptor g.content result

end Discv5.Reply.X86_64
