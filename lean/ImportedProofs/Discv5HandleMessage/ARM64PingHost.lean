import Equal.Discv5OnPingARM64

namespace Discv5.OnPing.ARM64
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
variable {r : Request} {d : Table}
variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))}

/-- Platform and child mappings for calls from handle_message. The
    dispatcher establishes the incoming data and register arguments. -/
structure MessageHost (validLayout : l.Valid i) (r : Request) (d : Table) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) : Prop where
  image : ∀ a, (callerCode initial).Contains a → code a
  field : FieldMapping (first initial) d code
  item : ∀ s xs, Discv5.Requirements.MsgField.ARM64.Completed (first initial) s xs →
    ItemUInt.ARM64.PingMapping (uintCall initial.pc s) code
  middle : ∀ s xs, Discv5.Requirements.MsgField.ARM64.Completed (first initial) s xs →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  test : ∀ s xs, Discv5.Requirements.MsgField.ARM64.Completed (first initial) s xs →
    ∀ t ys, ItemUInt.ARM64.Completed (uintCall initial.pc s) t ys →
    ∀ j : Site, t.mem.canExec (sitePC initial.pc j) 4 = true
  drop : ∀ e t y, Probed initial e t y → selected t = 0#64 →
    ∀ q, (stack initial).Contains q → y.mem.canRead q 1 = true
  idMap : ∀ s, Accepted initial s →
    ReqidOut.ARM64.TalkMapping (identifierCall initial.pc s) code
  idRead0 : ∀ s, Accepted initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  seqMap : ∀ s, Identified initial s →
    ScalarMapping (sequenceCall initial.pc l.state r.sequence s) code
  seqRead0 : ∀ s, Identified initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  seqRead1 : ∀ s, Identified initial s →
    s.mem.canRead (l.scratch.base+8#64) 8 = true
  seqRead2 : ∀ s, Identified initial s →
    s.mem.canRead (l.state+104#64) 8 = true
  ipMap : ∀ s, Sequenced l r initial s →
    BytesMapping (bytesCall initial.pc r.family s) code
  ipRead0 : ∀ s, Sequenced l r initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  ipRead1 : ∀ s, Sequenced l r initial s →
    s.mem.canRead (sender l+8#64) 8 = true
  portMap : ∀ s, Addressed l r initial s →
    ScalarMapping (portCall initial.pc r.portWord s) code
  portRead0 : ∀ s, Addressed l r initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  portRead1 : ∀ s, Addressed l r initial s →
    s.mem.canRead (sender l+0#64) 8 = true
  replyMap : ∀ s, Ported l r initial s →
    Reply.ARM64.TalkHost validLayout c (replyCall initial.pc s)
  replyRead0 : ∀ s, Ported l r initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  exit : ∀ s, Ported l r initial s →
    ∀ ys v, Reply.ARM64.Execution c (replyCall initial.pc s) ys v →
    (∀ j : Site, v.mem.canExec (sitePC initial.pc j) 4 = true) ∧
    (∀ q, (stack initial).Contains q → v.mem.canRead q 1 = true)
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

theorem message_entry {validLayout : l.Valid i} (host : MessageHost validLayout r d c initial)
    (origin : Start l i r code initial)
    (incoming : Table.Incoming initial.mem l d) :
    Entry r d c initial := by
  exact ⟨⟨⟨origin,incoming,host.field,host.item,host.middle,host.test⟩,host.drop,host.idMap,host.idRead0,host.seqMap,host.seqRead0,host.seqRead1,host.seqRead2,host.ipMap,host.ipRead0,host.ipRead1,host.portMap,host.portRead0,host.portRead1,host.replyMap,host.replyRead0,host.exit⟩,host.fetch,host.data⟩

end Discv5.OnPing.ARM64
