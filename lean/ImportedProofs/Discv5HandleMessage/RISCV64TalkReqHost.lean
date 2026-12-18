import Equal.Discv5OnTalkReqRISCV64

namespace Discv5.OnTalkReq.RISCV64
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
variable {id : Id}
variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))}

/-- Platform and child mappings for calls from handle_message. The
    dispatcher establishes the incoming data and register arguments. -/
structure MessageHost (validLayout : l.Valid i) (base : Address) (id : Id) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) : Prop where
  image : ∀ a, (callerCode base).Contains a → code a
  distinct : Reply.RISCV64.Unique p l (loan l code)
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  savedRegion : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
    Ready p t base (link initial)
  finish : ReqidOut.RISCV64.TalkMapping p (first p base initial l) (childPC base .identifier) code
  host : ∀ t xs, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs →
    Reply.RISCV64.TalkHost (childPC base .reply) validLayout c (second p base l id t)
  region : ∀ t xs, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs →
    ∀ u, Kept t u → u.mem = t.mem → Ready p u base (link initial)
  byte : ∀ t xs, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs →
    StoreBE.RISCV64.OrdinaryByteWrite (put (prepared t base) .nextPC (sitePC base 18))
      (OnTalkReq.destination l id) (p.physical (OnTalkReq.destination l id))
  resume : ∀ t xs, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs →
    ∀ u, Kept (appended p t base (OnTalkReq.destination l id)) u → u.mem = (appended p t base (OnTalkReq.destination l id)).mem → Ready p u base (link initial)
  exit : ∀ t xs, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs →
    ∀ ys v, Reply.RISCV64.Execution (childPC base .reply) c (second p base l id t) ys v → ExitPlatform p initial v base
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l id q → p.readable q ∧ p.writable q

theorem message_entry {validLayout : l.Valid i} (host : MessageHost validLayout base id c initial)
    (origin : Start p base l i id code initial) :
    Entry base id c initial := by
  exact ⟨⟨origin,host.finish,host.host,host.region,host.byte,host.resume,host.exit⟩,host.fetch,host.data⟩

end Discv5.OnTalkReq.RISCV64
