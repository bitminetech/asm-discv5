import ImportedProofs.Discv5NodesSend.X86_64CopySafe

namespace Discv5.NodesSend.X86_64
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

open SendMessage (Every Covers)
variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {v : Cpu} {e : Trace}

structure Protected (auth : MsgFinish.X86_64.Authority) (r : Request) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial v : Cpu) (e : Trace) : Prop where
  localOps : Every (Authorized l (callerCode initial).Contains) (wrapper e)
  mapped : ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write
  opening : ∃ u w b, OpenedAt auth l r initial e.opening u w b ∧
    (∀ ev ∈ e.opening.idBytes, ReqidOut.X86_64.Granted (access auth) (first initial) ev ∧ IdSafe l code ev) ∧
    (∀ ev ∈ e.opening.total, RLPUInt.X86_64.Granted (scalarAuthority auth) (scalarCall initial.rip u) ev ∧ WordSafe l code ev) ∧
    (∀ ev ∈ e.opening.header, RLPHeader.X86_64.Granted (headerAuthority auth) (headerCall initial.rip w) ev ∧ HeaderSafe l code ev)
  copies : ∀ k (bound : k < e.rounds.length), ∃ fit : k < r.records.length,
    ∃ s u w, CopiedAt auth l r initial k r.records[k] e.rounds[k] s u w ∧
      RecordSafe auth l code (recordCall initial.rip (picked initial.rip r.records[k].selector s)) e.rounds[k].record ∧
      CopySafe auth l code (copyCall initial.rip u) e.rounds[k].copy
  send : ∃ m z, Selected r initial r.records.length m ∧
    Reply.X86_64.Entry auth (response r) c (replyCall initial.rip m) ∧
    Reply.X86_64.Execution c (replyCall initial.rip m) e.reply z ∧ v.mem = z.mem ∧
    Reply.X86_64.Protected auth c (replyCall initial.rip m) z e.reply
  depth : l.depth + (Reply.upper l).bytes + (outer l).bytes = 4176

theorem protection (h : Entry auth r c initial) (run : Execution c initial e v) :
    Protected auth r c initial v e := by
  have out := decompose h.env run
  obtain ⟨_,_,_,p1⟩ := out.walk.opened
  refine ⟨local_safe h.env run,local_mapped h run,
    ⟨_,_,_,p1,safe_id h.env p1,safe_total h.env p1,safe_list h.env p1⟩,?_,?_,?_⟩
  · intro j bound
    obtain ⟨_,fit,_,_,_,part⟩ := out.walk.parts j bound
    exact ⟨fit,_,_,_,part,safe_record h part fit rfl,safe_copy h part fit rfl⟩
  · obtain ⟨m,z,atReply,host,body,eq⟩ := out.reply
    exact ⟨m,z,atReply,host,body,eq,
      links.send.memorySafety.2 auth l i (response r) (loan l code) c (replyCall initial.rip m) host _ _ body⟩
  rw [Layout.depth_exact,outer,Reply.upper,h.env.origin.arch]
  rfl

/-- Every wrapper and child access is classified above. Concurrent calls must
    preserve shared text and stay disjoint from the invocation's private data. -/
structure RaceFree (auth : MsgFinish.X86_64.Authority) (r : Request) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial v : Cpu) (e : Trace) : Prop where
  text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q
  protectedOps : Protected auth r c initial v e
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    Reply.Compatible l (loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  send : ∃ m z, Selected r initial r.records.length m ∧
    Reply.X86_64.Entry auth (response r) c (replyCall initial.rip m) ∧
    Reply.X86_64.Execution c (replyCall initial.rip m) e.reply z ∧ v.mem = z.mem ∧
    Reply.X86_64.RaceFree c (replyCall initial.rip m) z e.reply

theorem race_free (h : Entry auth r c initial) (run : Execution c initial e v) :
    RaceFree auth r c initial v e := by
  have out := decompose h.env run
  refine ⟨out.text,protection h run,fun _ _ p => ⟨p.shared,p.separate,p.child⟩,
    fun _ _ p => local_private h.env run p,?_⟩
  obtain ⟨m,z,atReply,host,body,eq⟩ := out.reply
  exact ⟨m,z,atReply,host,body,eq,
    links.send.concurrency auth l i (response r) (loan l code) c (replyCall initial.rip m) host _ _ body⟩

end Discv5.NodesSend.X86_64
