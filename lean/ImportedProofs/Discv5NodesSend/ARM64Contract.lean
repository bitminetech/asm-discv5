import ImportedProofs.Discv5NodesSend.ARM64CopySafe

namespace Discv5.NodesSend.ARM64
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

open SendMessage (Every Covers)
variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {v : State} {e : Trace}

structure Protected (r : Request) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial v : State) (e : Trace) : Prop where
  localOps : Every (Authorized l (callerCode initial).Contains) (wrapper e)
  mapped : ∀ op ∈ wrapper e, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write
  opening : ∃ u w b, OpenedAt l r initial e.opening u w b ∧
    (∀ ev ∈ e.opening.idBytes, ReqidOut.ARM64.Granted (first initial) ev ∧ IdSafe l code ev) ∧
    (∀ ev ∈ e.opening.total, RLPUInt.ARM64.Granted (scalarCall initial.pc u) ev ∧ WordSafe l code ev) ∧
    (∀ ev ∈ e.opening.header, RLPHeader.ARM64.Granted (headerCall initial.pc w) ev ∧ HeaderSafe l code ev)
  copies : ∀ k (bound : k < e.rounds.length), ∃ fit : k < r.records.length,
    ∃ s u w, CopiedAt l r initial k r.records[k] e.rounds[k] s u w ∧
      RecordSafe l code (recordCall initial.pc (picked initial.pc l.scratch.base r.records[k].selector s)) e.rounds[k].record ∧
      CopySafe l code (copyCall initial.pc u) e.rounds[k].copy
  send : ∃ m z, Selected r initial r.records.length m ∧
    Reply.ARM64.Entry (response r) c (replyCall initial.pc m) ∧
    Reply.ARM64.Execution c (replyCall initial.pc m) e.reply z ∧ v.mem = z.mem ∧
    Reply.ARM64.Protected c (replyCall initial.pc m) z e.reply
  depth : l.depth + (Reply.upper l).bytes + (outer l).bytes = 4272

theorem protection (h : Entry r c initial) (run : Execution c initial e v) :
    Protected r c initial v e := by
  have out := decompose h.env run
  obtain ⟨_,_,_,p1⟩ := out.walk.opened
  refine ⟨local_safe h.env run,local_mapped h run,
    ⟨_,_,_,p1,safe_id h.env p1,safe_total h.env p1,safe_list h.env p1⟩,?_,?_,?_⟩
  · intro j bound
    obtain ⟨_,fit,_,_,_,part⟩ := out.walk.parts j bound
    exact ⟨fit,_,_,_,part,safe_record h part fit rfl,safe_copy h part fit rfl⟩
  · obtain ⟨m,z,atReply,host,body,eq⟩ := out.reply
    exact ⟨m,z,atReply,host,body,eq,
      links.send.memorySafety.2 l i (response r) (loan l code) c (replyCall initial.pc m) host _ _ body⟩
  rw [Layout.depth_exact,outer,Reply.upper,h.env.origin.arch]
  rfl

/-- Every wrapper and child access is classified above. Concurrent calls must
    preserve shared text and stay disjoint from the invocation's private data. -/
structure RaceFree (r : Request) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial v : State) (e : Trace) : Prop where
  text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q
  protectedOps : Protected r c initial v e
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    Reply.Compatible l (loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ wrapper e, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  send : ∃ m z, Selected r initial r.records.length m ∧
    Reply.ARM64.Entry (response r) c (replyCall initial.pc m) ∧
    Reply.ARM64.Execution c (replyCall initial.pc m) e.reply z ∧ v.mem = z.mem ∧
    Reply.ARM64.RaceFree c (replyCall initial.pc m) z e.reply

theorem race_free (h : Entry r c initial) (run : Execution c initial e v) :
    RaceFree r c initial v e := by
  have out := decompose h.env run
  refine ⟨out.text,protection h run,fun _ _ p => ⟨p.shared,p.separate,p.child⟩,
    fun _ _ p => local_private h.env run p,?_⟩
  obtain ⟨m,z,atReply,host,body,eq⟩ := out.reply
  exact ⟨m,z,atReply,host,body,eq,
    links.send.concurrency l i (response r) (loan l code) c (replyCall initial.pc m) host _ _ body⟩

end Discv5.NodesSend.ARM64
