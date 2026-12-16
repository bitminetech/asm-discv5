import ImportedProofs.Discv5OnPing.X86_64FieldSafe

namespace Discv5.OnPing.X86_64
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
variable {d : Table} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {v : Cpu} {e : Trace}

structure Protected (auth : MsgFinish.X86_64.Authority) (r : Request) (d : Table) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial v : Cpu) (e : Trace) : Prop where
  localOps : Every (Authorized l (callerCode initial).Contains) (wrapper e)
  mapped : ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write
  probe : ∃ s t y, ProbedPath l d initial e.probe s t y ∧
    FieldSafe auth l d code (first initial) e.probe ∧
    ∀ ev ∈ e.probe.item, ItemUInt.X86_64.Granted (itemAuthority auth) (uintCall initial.rip s) ev ∧ ItemSafe l code ev
  answer : ∀ a, e.answer = some a →
    ∃ y u w k m z, Route auth r c initial y a u w k m z ∧
      (∀ ev ∈ a.idBytes, ReqidOut.X86_64.Granted (access auth) (identifierCall initial.rip y) ev ∧ IdSafe l code ev) ∧
      (∀ ev ∈ a.sequence, RLPUInt.X86_64.Granted (scalarAuthority auth) (sequenceCall initial.rip l.state r.sequence u) ev ∧ WordSafe l code ev) ∧
      (∀ ev ∈ a.ip, RLPBytes.X86_64.Granted (bytesAuthority auth) (bytesCall initial.rip r.family w) ev ∧ AddressSafe l code ev) ∧
      (∀ ev ∈ a.port, RLPUInt.X86_64.Granted (scalarAuthority auth) (portCall initial.rip r.portWord k) ev ∧ WordSafe l code ev) ∧
      Reply.X86_64.Protected auth c (replyCall initial.rip m) z a.send
  depth : l.depth + (Reply.upper l).bytes + (outer l).bytes = 4176

theorem protection (h : Entry auth r d c initial) (run : Execution c initial e v) :
    Protected auth r d c initial v e := by
  have out := decompose h.env run
  obtain ⟨_,_,_,p1⟩ := out.probe
  refine ⟨local_safe h.env run,local_mapped h run,
    ⟨_,_,_,p1,safe_field h.env p1,safe_item h.env p1⟩,?_,?_⟩
  · intro a hit
    have result := out.result
    rw [hit] at result
    obtain ⟨_,_,_,_,_,_,path1,_⟩ := result.2.2
    exact ⟨_,_,_,_,_,_,path1,safe_id h.env path1,safe_seq h.env path1,
      safe_ip h.env path1,safe_port h.env path1,
      links.send.memorySafety.2 auth l i (response r) (loan l code) c _ path1.replyEntry _ _ path1.replyCall⟩
  rw [Layout.depth_exact,outer,Reply.upper,h.env.front.origin.arch]
  rfl

/-- Field and item reads and all encoder accesses are classified by Protected.
    A peer cannot write the shared text or access any of these private bytes. -/
structure RaceFree (auth : MsgFinish.X86_64.Authority) (r : Request) (d : Table) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial v : Cpu) (e : Trace) : Prop where
  text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q
  protectedOps : Protected auth r d c initial v e
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    Reply.Compatible l (loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  send : ∀ a, e.answer = some a →
    ∃ y u w k m z, Route auth r c initial y a u w k m z ∧
      Reply.X86_64.RaceFree c (replyCall initial.rip m) z a.send

theorem race_free (h : Entry auth r d c initial) (run : Execution c initial e v) :
    RaceFree auth r d c initial v e := by
  have out := decompose h.env run
  refine ⟨out.text,protection h run,fun _ _ p => ⟨p.shared,p.separate,p.child⟩,
    fun _ _ p => local_private h.env run p,?_⟩
  intro a hit
  have result := out.result
  rw [hit] at result
  obtain ⟨_,_,_,_,_,_,path1,_⟩ := result.2.2
  exact ⟨_,_,_,_,_,_,path1,links.send.concurrency auth l i (response r) (loan l code) c _
    path1.replyEntry _ _ path1.replyCall⟩

end Discv5.OnPing.X86_64
