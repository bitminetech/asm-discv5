import ImportedProofs.Discv5OnTalkReq.X86_64First

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

theorem finish_effect {xs} (h : Args l id s) (g : Space l i id code)
    (entry : ReqidOut.X86_64.Entry (access auth) s)
    (run : ReqidOut.X86_64.Completed s t xs) :
    PartialFrame l code id (byteView s.mem) (byteView t.mem) := by
  have safe := links.finish.memorySafety (access auth) s t xs entry run
  intro q _ st free
  exact safe.2 q (fun e => free (h.write e)) (fun e => st (h.stack_in g e))

theorem finish_bytes {xs} (h : Args l id s)
    (entry : ReqidOut.X86_64.Entry (access auth) s)
    (run : ReqidOut.X86_64.Completed s t xs) :
    t.regs.rax = OnTalkReq.destination l id ∧
    ∀ j (hj : j < (ReqidOut.reference id).length),
      (byteView t.mem).read8 ((Reply.payload l).base + BitVec.ofNat 64 j) = (ReqidOut.reference id)[j] := by
  obtain ⟨last,data⟩ := links.finish.reference (access auth) s t xs entry run
  rw [h.dst,h.bytes] at last
  rw [h.dst,h.encoded,RLPBytes.X86_64.readBytes,Reply.X86_64.bytes_view] at data
  refine ⟨last,?_⟩
  intro j hj
  rw [← Reply.read_index _ _ _ _ hj]
  exact List.getElem_of_eq data (by rwa [Copy.ARM64.readBytes_length])

end Discv5.OnTalkReq.X86_64
