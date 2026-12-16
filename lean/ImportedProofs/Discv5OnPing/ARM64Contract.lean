import ImportedProofs.Discv5OnPing.ARM64FieldSafe

namespace Discv5.OnPing.ARM64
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
variable {d : Table} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {v : State} {e : Trace}

structure Protected (r : Request) (d : Table) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial v : State) (e : Trace) : Prop where
  localOps : Every (Authorized l (callerCode initial).Contains) (wrapper e)
  mapped : ∀ op ∈ wrapper e, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write
  probe : ∃ s t y, ProbedPath l d initial e.probe s t y ∧
    FieldSafe l d code (first initial) e.probe ∧
    ∀ ev ∈ e.probe.item, ItemUInt.ARM64.Granted (uintCall initial.pc s) ev ∧ ItemSafe l code ev
  answer : ∀ a, e.answer = some a →
    ∃ y u w k m z, Route r c initial y a u w k m z ∧
      (∀ ev ∈ a.idBytes, ReqidOut.ARM64.Granted (identifierCall initial.pc y) ev ∧ IdSafe l code ev) ∧
      (∀ ev ∈ a.sequence, RLPUInt.ARM64.Granted (sequenceCall initial.pc l.state r.sequence u) ev ∧ WordSafe l code ev) ∧
      (∀ ev ∈ a.ip, RLPBytes.ARM64.Granted (bytesCall initial.pc r.family w) ev ∧ AddressSafe l code ev) ∧
      (∀ ev ∈ a.port, RLPUInt.ARM64.Granted (portCall initial.pc r.portWord k) ev ∧ WordSafe l code ev) ∧
      Reply.ARM64.Protected c (replyCall initial.pc m) z a.send
  depth : l.depth + (Reply.upper l).bytes + (outer l).bytes = 4272

theorem protection (h : Entry r d c initial) (run : Execution c initial e v) :
    Protected r d c initial v e := by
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
      links.send.memorySafety.2 l i (response r) (loan l code) c _ path1.replyEntry _ _ path1.replyCall⟩
  rw [Layout.depth_exact,outer,Reply.upper,h.env.front.origin.arch]
  rfl

/-- Field and item reads and all encoder accesses are classified by Protected.
    A peer cannot write the shared text or access any of these private bytes. -/
structure RaceFree (r : Request) (d : Table) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial v : State) (e : Trace) : Prop where
  text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q
  protectedOps : Protected r d c initial v e
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    Reply.Compatible l (loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ wrapper e, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  send : ∀ a, e.answer = some a →
    ∃ y u w k m z, Route r c initial y a u w k m z ∧
      Reply.ARM64.RaceFree c (replyCall initial.pc m) z a.send

theorem race_free (h : Entry r d c initial) (run : Execution c initial e v) :
    RaceFree r d c initial v e := by
  have out := decompose h.env run
  refine ⟨out.text,protection h run,fun _ _ p => ⟨p.shared,p.separate,p.child⟩,
    fun _ _ p => local_private h.env run p,?_⟩
  intro a hit
  have result := out.result
  rw [hit] at result
  obtain ⟨_,_,_,_,_,_,path1,_⟩ := result.2.2
  exact ⟨_,_,_,_,_,_,path1,links.send.concurrency l i (response r) (loan l code) c _
    path1.replyEntry _ _ path1.replyCall⟩

end Discv5.OnPing.ARM64
