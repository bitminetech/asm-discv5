import Equal.Discv5OnTalkReqARM64

namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)
open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

variable {l : Layout} {i : Input} {code : Address → Prop} {initial : State}
variable {id : Id}
variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))}

/-- Platform and child mappings for calls from handle_message. The
    dispatcher establishes the incoming data and register arguments. -/
structure MessageHost (validLayout : l.Valid i) (id : Id) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) : Prop where
  image : ∀ a, (callerCode initial).Contains a → code a
  finish : ReqidOut.ARM64.TalkMapping (first initial) code
  host : ∀ t xs, ReqidOut.ARM64.Completed (first initial) t xs →
    Reply.ARM64.TalkHost validLayout c (second initial.pc t)
  exec : ∀ t xs, ReqidOut.ARM64.Completed (first initial) t xs →
    (∀ j : Site, t.mem.canExec (sitePC initial.pc j) 4 = true) ∧
    t.mem.canWrite (OnTalkReq.destination l id) 1 = true
  exit : ∀ t xs, ReqidOut.ARM64.Completed (first initial) t xs →
    ∀ ys v, Reply.ARM64.Execution c (second initial.pc t) ys v →
    (∀ j : Site, v.mem.canExec (sitePC initial.pc j) 4 = true) ∧
    (∀ q, (stack initial).Contains q → v.mem.canRead q 1 = true)
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l id q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

theorem message_entry {validLayout : l.Valid i} (host : MessageHost validLayout id c initial)
    (origin : Start l i id code initial) :
    Entry id c initial := by
  exact ⟨⟨origin,host.finish,host.host,host.exec,host.exit⟩,host.fetch,host.data⟩

end Discv5.OnTalkReq.ARM64
