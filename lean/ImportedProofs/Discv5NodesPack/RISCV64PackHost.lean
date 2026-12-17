import ImportedProofs.Discv5NodesPack.RISCV64ReadRule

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

open SendMessage (Covers Every)

open Discv5.Bucket.RISCV64 (Stable OrdinaryWordWrite)
structure PackHost (base : Address) (v : l.Valid i) (r : Request) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) : Prop where
  image : ∀ a, (callerCode base).Contains a → code a
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
    Ready p t base (link initial)
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains (link initial)
  callerLoaded : ImageMapped (view p initial) base linkedBytes
  profile : ∀ t, Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Stable p initial t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Stable p initial t → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack initial).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, (callerCode base).Contains a → (stack initial).Contains b → p.physical a ≠ p.physical b
  idMap : ReqidOut.RISCV64.TalkMapping p (first p base initial l r) (childPC base .identifier) code
  totalMap : ∀ s, Identified p base l r initial s →
    ScalarMapping p (scalarCall s base r.total) (childPC base .scalar) code
  listMap : ∀ s, Counted p base l r initial s →
    HeaderMapping p (headerCall s base r.size) (childPC base .header) code
  recordMap : ∀ k rec s, Selected p base r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → RecordMapping p (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base)
  copyMap : ∀ k rec s, Borrowed p base l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → CopyMapping p base (copyCall s base rec.size (rec.ptr l) (atField l (assembled r k).length)) code
  totalRead : ∀ s, Identified p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  listRead : ∀ s, Counted p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  beginRead : ∀ s, Listed p base l r initial s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  testRead : ∀ k s, Reached p base initial k s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  recordRead : ∀ k rec s, Selected p base r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  copyRead : ∀ k rec s, Borrowed p base l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  nextRead : ∀ k rec s, Copied p base l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  replyRead : ∀ s, Selected p base r initial r.records.length s →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  selector : ∀ k rec s, Selected p base r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ u, Kept s u → u.mem = s.mem → WordRead p u (cell l.scratch.base (index r k))
  replyMap : ∀ s, Selected p base r initial r.records.length s →
    Reply.RISCV64.TalkHost (childPC base .reply) v c (replyCall s base l.scratch.base (atField l (response r).payload.length))
  exit : ∀ s, Selected p base r initial r.records.length s →
    ∀ ys v, Reply.RISCV64.Execution (childPC base .reply) c (replyCall s base l.scratch.base (atField l (response r).payload.length)) ys v →
    ExitPlatform p initial v base
  recordText : ∀ k rec s, Selected p base r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] →
      ∀ q, (Discv5.Requirements.ResultRecord.RISCV64.codeExtent (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base)).Contains q → code q
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

theorem PackHost.join {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))}
    (o : Start p base l i r code initial)
    (h : PackHost base o.space.inner.valid r c initial) :
    Entry base r c initial :=
  ⟨⟨o, h.idMap, h.totalMap, h.listMap, h.recordMap, h.copyMap, h.totalRead, h.listRead, h.beginRead, h.testRead, h.recordRead, h.copyRead, h.nextRead, h.replyRead, h.selector, h.replyMap, h.exit⟩, h.recordText, h.fetch, h.data⟩

end Discv5.NodesSend.RISCV64
