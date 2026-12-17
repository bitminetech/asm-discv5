import ImportedProofs.Discv5NodesSend.RISCV64CopySafe

noncomputable section

namespace Discv5.NodesSend.RISCV64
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

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open SendMessage (Every Covers)
variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {v : Machine} {e : Trace}

structure Protected (base : Address) (r : Request) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial v : Machine) (e : Trace) : Prop where
  localOps : Every (Authorized l (callerCode base).Contains) (wrapper e)
  mapped : ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write
  opening : ∃ u w b, OpenedAt p base l r initial e.opening u w b ∧
    (∀ ev ∈ e.opening.idBytes, ReqidOut.RISCV64.Granted p (first p base initial l r) (childPC base .identifier) ev ∧ IdSafe l code ev) ∧
    (∀ ev ∈ e.opening.total, RLPUInt.RISCV64.Granted (scalarLayout p) (childPC base .scalar) (scalarCall u base r.total) ev ∧ WordSafe l code ev) ∧
    (∀ ev ∈ e.opening.header, RLPHeader.RISCV64.Granted (scalarLayout p) (childPC base .header) (headerCall w base r.size) ev ∧ HeaderSafe l code ev)
  copies : ∀ k (bound : k < e.rounds.length), ∃ fit : k < r.records.length,
    ∃ s u w, CopiedAt p base l r initial k r.records[k] e.rounds[k] s u w ∧
      RecordSafe p l code (recordCall (picked base l.scratch.base (index r k) r.records[k].selector s) base l.scratch.base) e.rounds[k].record ∧
      CopySafe p l code e.rounds[k].copy
  send : ∃ m z, Selected p base r initial r.records.length m ∧
    Reply.RISCV64.Entry (childPC base .reply) (response r) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) ∧
    Reply.RISCV64.Execution (childPC base .reply) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) e.reply z ∧ v.mem = z.mem ∧
    Reply.RISCV64.Protected (childPC base .reply) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) z e.reply
  depth : l.depth + (Reply.upper l).bytes + (outer l).bytes = 4400

theorem protection (h : Entry base r c initial) (run : Execution base c initial e v) :
    Protected base r c initial v e := by
  have out := decompose h.env run
  obtain ⟨_,_,_,p1⟩ := out.walk.opened
  refine ⟨local_safe h.env run,local_mapped h run,
    ⟨_,_,_,p1,safe_id h.env p1,safe_total h.env p1,safe_list h.env p1⟩,?_,?_,?_⟩
  · intro j bound
    obtain ⟨_,fit,_,_,_,part⟩ := out.walk.parts j bound
    exact ⟨fit,_,_,_,part,safe_record h part fit rfl,safe_copy h part fit rfl⟩
  · obtain ⟨m,z,atReply,host,body,eq⟩ := out.reply
    exact ⟨m,z,atReply,host,body,eq,
      links.send.memorySafety.2 p (childPC base .reply) l i (response r) (loan l code) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) host _ _ body⟩
  rw [Layout.depth_exact,outer,Reply.upper,h.env.origin.arch]
  rfl

/-- Every wrapper and child access is classified above. Concurrent calls must
    preserve shared text and stay disjoint from the invocation's private data. -/
structure RaceFree (base : Address) (r : Request) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial v : Machine) (e : Trace) : Prop where
  text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q
  protectedOps : Protected base r c initial v e
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    Reply.Compatible l (loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  send : ∃ m z, Selected p base r initial r.records.length m ∧
    Reply.RISCV64.Entry (childPC base .reply) (response r) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) ∧
    Reply.RISCV64.Execution (childPC base .reply) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) e.reply z ∧ v.mem = z.mem ∧
    Reply.RISCV64.RaceFree (childPC base .reply) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) z e.reply

theorem race_free (h : Entry base r c initial) (run : Execution base c initial e v) :
    RaceFree base r c initial v e := by
  have out := decompose h.env run
  refine ⟨out.text,protection h run,fun _ _ p => ⟨p.shared,p.separate,p.child⟩,
    fun _ _ p => local_private h.env run p,?_⟩
  obtain ⟨m,z,atReply,host,body,eq⟩ := out.reply
  exact ⟨m,z,atReply,host,body,eq,
    links.send.concurrency p (childPC base .reply) l i (response r) (loan l code) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) host _ _ body⟩

end Discv5.NodesSend.RISCV64
