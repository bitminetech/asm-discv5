import Equal.Discv5OnPingRISCV64

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

variable {l : Layout} {i : Input} {code : Address → Prop} {initial : Machine}
variable {p : Placement} {base : Address}
variable {r : Request} {d : Table}
variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))}

/-- Platform and child mappings for calls from handle_message. The
    dispatcher establishes the incoming data and register arguments. -/
structure MessageHost (validLayout : l.Valid i) (base : Address) (r : Request) (d : Table) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) : Prop where
  image : ∀ a, (callerCode base).Contains a → code a
  distinct : Reply.RISCV64.Unique p l (loan l code)
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  savedRegion : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
    Ready p t base (link initial)
  field : FieldMapping p (first p base initial l) d code
  item : ∀ s xs, Discv5.Requirements.MsgField.RISCV64.Completed (first p base initial l) s xs →
    ItemUInt.RISCV64.PingMapping (ReqidOut.RISCV64.layout p) (uintCall s base (d.field l) l.scratch.base) (childPC base .uint) code
  middle : ∀ s xs, Discv5.Requirements.MsgField.RISCV64.Completed (first p base initial l) s xs →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  test : ∀ s xs, Discv5.Requirements.MsgField.RISCV64.Completed (first p base initial l) s xs →
    ∀ t ys, ItemUInt.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .uint) (uintCall s base (d.field l) l.scratch.base) t ys →
    ∀ u, Kept t u → u.mem = t.mem → Ready p u base (link initial)
  drop : ∀ e t y, Probed p base initial e t y → selected t = 0#64 →
    ExitPlatform p initial y base
  idMap : ∀ s, Accepted p base initial s →
    ReqidOut.RISCV64.TalkMapping p (identifierCall s base l.scratch.base) (childPC base .identifier) code
  idRead0 : ∀ s, Accepted p base initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  seqMap : ∀ s, Identified p base l initial s →
    ScalarMapping p (sequenceCall base l.state r.sequence s) (childPC base .scalar) code
  seqRead0 : ∀ s, Identified p base l initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  seqRead1 : ∀ s, Identified p base l initial s →
    ∀ u, Kept s u → u.mem = s.mem → WordRead p u (l.scratch.base+8#64)
  seqRead2 : ∀ s, Identified p base l initial s →
    ∀ u, Kept s u → u.mem = s.mem → WordRead p u (l.state+104#64)
  ipMap : ∀ s, Sequenced p base l r initial s →
    BytesMapping p (bytesCall base (sender l) r.family s) (childPC base .bytes) code
  ipRead0 : ∀ s, Sequenced p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  ipRead1 : ∀ s, Sequenced p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → WordRead p u (sender l+8#64)
  portMap : ∀ s, Addressed p base l r initial s →
    ScalarMapping p (portCall base r.portWord s) (childPC base .scalar) code
  portRead0 : ∀ s, Addressed p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  portRead1 : ∀ s, Addressed p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → WordRead p u (sender l+0#64)
  replyMap : ∀ s, Ported p base l r initial s →
    Reply.RISCV64.TalkHost (childPC base .reply) validLayout c (replyCall s base (atField l (response r).payload.length) l.scratch.base)
  replyRead0 : ∀ s, Ported p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  exit : ∀ s, Ported p base l r initial s →
    ∀ ys v, Reply.RISCV64.Execution (childPC base .reply) c (replyCall s base (atField l (response r).payload.length) l.scratch.base) ys v →
    ExitPlatform p initial v base
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

theorem message_entry {validLayout : l.Valid i} (host : MessageHost validLayout base r d c initial)
    (origin : Start p base l i r code initial)
    (incoming : Table.Incoming (ramView p initial) l d) :
    Entry base r d c initial := by
  exact ⟨⟨⟨origin,incoming,host.field,host.item,host.middle,host.test⟩,host.drop,host.idMap,host.idRead0,host.seqMap,host.seqRead0,host.seqRead1,host.seqRead2,host.ipMap,host.ipRead0,host.ipRead1,host.portMap,host.portRead0,host.portRead1,host.replyMap,host.replyRead0,host.exit⟩,host.fetch,host.data⟩

end Discv5.OnPing.RISCV64
