import Equal.Discv5OnPingX86_64

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)
open Discv5.NodeAdd.X86_64 (Access)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

variable {l : Layout} {i : Input} {code : Address → Prop} {initial : Cpu}
variable {auth : MsgFinish.X86_64.Authority}
variable {r : Request} {d : Table}
variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))}

/-- Platform and child mappings for calls from handle_message. The
    dispatcher establishes the incoming data and register arguments. -/
structure MessageHost (validLayout : l.Valid i) (auth : MsgFinish.X86_64.Authority) (r : Request) (d : Table) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) : Prop where
  exitValid : canonical (sitePC initial.rip 36) = true
  image : ∀ a, (callerCode initial).Contains a → code a
  child : ∀ k, canonical (childPC initial.rip k) = true
  back : canonical (continuation initial) = true
  field : FieldMapping auth (first initial) d code
  item : ∀ s xs, Discv5.Requirements.MsgField.X86_64.Completed (first initial) s xs →
    ItemUInt.X86_64.PingMapping (itemAuthority auth) (uintCall initial.rip s) code
  idMap : ∀ s, Accepted initial s →
    ReqidOut.X86_64.TalkMapping (access auth) (identifierCall initial.rip s) code
  seqMap : ∀ s, Identified initial s →
    ScalarMapping auth (sequenceCall initial.rip l.state r.sequence s) code
  ipMap : ∀ s, Sequenced l r initial s →
    BytesMapping auth (bytesCall initial.rip r.family s) code
  portMap : ∀ s, Addressed l r initial s →
    ScalarMapping auth (portCall initial.rip r.portWord s) code
  replyMap : ∀ s, Ported l r initial s →
    Reply.X86_64.TalkHost auth validLayout c (replyCall initial.rip s)
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q

theorem message_entry {validLayout : l.Valid i} (host : MessageHost validLayout auth r d c initial)
    (origin : Start l i r code initial)
    (incoming : Table.Incoming (byteView initial.mem) l d) :
    Entry auth r d c initial := by
  exact ⟨⟨⟨origin,incoming,host.field,host.item⟩,host.idMap,host.seqMap,host.ipMap,host.portMap,host.replyMap⟩,host.fetch,host.data⟩

end Discv5.OnPing.X86_64
