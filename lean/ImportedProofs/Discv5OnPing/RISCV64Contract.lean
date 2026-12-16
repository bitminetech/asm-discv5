import ImportedProofs.Discv5OnPing.RISCV64FieldSafe

noncomputable section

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

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open SendMessage (Every Covers)
variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {v : Machine} {e : Trace}

structure Protected (base : Address) (r : Request) (d : Table) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial v : Machine) (e : Trace) : Prop where
  localOps : Every (Authorized l (callerCode base).Contains) (wrapper e)
  mapped : ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write
  probe : ∃ s t y, ProbedPath p base l d initial e.probe s t y ∧
    FieldSafe p l code e.probe ∧
    ∀ ev ∈ e.probe.item, ItemUInt.RISCV64.Granted (ReqidOut.RISCV64.layout p) (childPC base .uint) (uintCall s base (d.field l) l.scratch.base) ev ∧ ItemSafe l code ev
  answer : ∀ a, e.answer = some a →
    ∃ y u w k m z, Route base r c initial y a u w k m z ∧
      (∀ ev ∈ a.idBytes, ReqidOut.RISCV64.Granted p (identifierCall y base l.scratch.base) (childPC base .identifier) ev ∧ IdSafe l code ev) ∧
      (∀ ev ∈ a.sequence, RLPUInt.RISCV64.Granted (scalarLayout p) (childPC base .scalar) (sequenceCall base l.state r.sequence u) ev ∧ WordSafe l code ev) ∧
      (∀ ev ∈ a.ip, RLPBytes.RISCV64.Granted (ReqidOut.RISCV64.layout p) (childPC base .bytes) (bytesCall base (sender l) r.family w) ev ∧ AddressSafe l code ev) ∧
      (∀ ev ∈ a.port, RLPUInt.RISCV64.Granted (scalarLayout p) (childPC base .scalar) (portCall base r.portWord k) ev ∧ WordSafe l code ev) ∧
      Reply.RISCV64.Protected (childPC base .reply) c (replyCall m base (atField l (response r).payload.length) l.scratch.base) z a.send
  depth : l.depth + (Reply.upper l).bytes + (outer l).bytes = 4400

theorem protection (h : Entry base r d c initial) (run : Execution base c initial e v) :
    Protected base r d c initial v e := by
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
      links.send.memorySafety.2 p (childPC base .reply) l i (response r) (loan l code) c _ path1.replyEntry _ _ path1.replyCall⟩
  rw [Layout.depth_exact,outer,Reply.upper,h.env.front.origin.arch]
  rfl

/-- Field and item reads and all encoder accesses are classified by Protected.
    A peer cannot write the shared text or access any of these private bytes. -/
structure RaceFree (base : Address) (r : Request) (d : Table) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial v : Machine) (e : Trace) : Prop where
  text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q
  protectedOps : Protected base r d c initial v e
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    Reply.Compatible l (loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  send : ∀ a, e.answer = some a →
    ∃ y u w k m z, Route base r c initial y a u w k m z ∧
      Reply.RISCV64.RaceFree (childPC base .reply) c (replyCall m base (atField l (response r).payload.length) l.scratch.base) z a.send

theorem race_free (h : Entry base r d c initial) (run : Execution base c initial e v) :
    RaceFree base r d c initial v e := by
  have out := decompose h.env run
  refine ⟨out.text,protection h run,fun _ _ p => ⟨p.shared,p.separate,p.child⟩,
    fun _ _ p => local_private h.env run p,?_⟩
  intro a hit
  have result := out.result
  rw [hit] at result
  obtain ⟨_,_,_,_,_,_,path1,_⟩ := result.2.2
  exact ⟨_,_,_,_,_,_,path1,links.send.concurrency p (childPC base .reply) l i (response r) (loan l code) c _
    path1.replyEntry _ _ path1.replyCall⟩

end Discv5.OnPing.RISCV64
