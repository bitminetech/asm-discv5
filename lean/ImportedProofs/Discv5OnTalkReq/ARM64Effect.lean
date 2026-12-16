import ImportedProofs.Discv5OnTalkReq.ARM64First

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

theorem finish_effect {xs} (h : Args l id s) (g : Space l i id code)
    (entry : ReqidOut.ARM64.Entry s)
    (run : ReqidOut.ARM64.Completed s t xs) :
    PartialFrame l code id s.mem t.mem := by
  have safe := links.finish.memorySafety s t xs entry run
  intro q _ st free
  apply Crypto.ARM64.Imported.read8_of_cell
  exact safe.2 q (fun e => free (h.write e)) (fun e => st (h.stack_in g e))

theorem finish_bytes {xs} (h : Args l id s)
    (entry : ReqidOut.ARM64.Entry s)
    (run : ReqidOut.ARM64.Completed s t xs) :
    t.readReg64 .x0 = OnTalkReq.destination l id ∧
    ∀ j (hj : j < (ReqidOut.reference id).length),
      t.mem.read8 ((Reply.payload l).base + BitVec.ofNat 64 j) = (ReqidOut.reference id)[j] := by
  obtain ⟨last,data⟩ := links.finish.reference s t xs entry run
  rw [h.dst,h.bytes] at last
  rw [h.dst,h.encoded] at data
  refine ⟨last,?_⟩
  intro j hj
  rw [← Reply.read_index _ _ _ _ hj]
  exact List.getElem_of_eq data (by rwa [Copy.ARM64.readBytes_length])

end Discv5.OnTalkReq.ARM64
