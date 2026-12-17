import ImportedProofs.Discv5NodesPack.ARM64ReadRule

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

open SendMessage (Covers Every)

structure PackHost (v : l.Valid i) (r : Request) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) : Prop where
  image : ∀ a, (callerCode initial).Contains a → code a
  callerImage : ImageLoaded initial.pc initial.mem
  callerCodeValid : (callerCode initial).Valid
  stackWrite : initial.mem.canWrite (stack initial).base 96 = true
  continuationSeparate : ¬(callerCode initial).Contains (continuation initial)
  idMap : ReqidOut.ARM64.TalkMapping (first initial) code
  totalMap : ∀ s, Identified l r initial s →
    ScalarMapping (scalarCall initial.pc s) code
  listMap : ∀ s, Counted l r initial s →
    HeaderMapping (headerCall initial.pc s) code
  recordMap : ∀ k rec s, Selected r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → RecordMapping (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s))
  copyMap : ∀ k rec s, Borrowed l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → CopyMapping (copyCall initial.pc s) code
  totalRead : ∀ s, Identified l r initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  listRead : ∀ s, Counted l r initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  beginRead : ∀ s, Listed l r initial s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  testRead : ∀ k s, Reached initial k s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  recordRead : ∀ k rec s, Selected r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  copyRead : ∀ k rec s, Borrowed l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  nextRead : ∀ k rec s, Copied l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  replyRead : ∀ s, Selected r initial r.records.length s →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  selector : ∀ k rec s, Selected r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → s.mem.canRead (cell l.scratch.base (index r k)) 8 = true
  replyMap : ∀ s, Selected r initial r.records.length s →
    Reply.ARM64.TalkHost v c (replyCall initial.pc s)
  exit : ∀ s, Selected r initial r.records.length s →
    ∀ ys v, Reply.ARM64.Execution c (replyCall initial.pc s) ys v →
    (∀ j : Site, v.mem.canExec (sitePC initial.pc j) 4 = true) ∧
    (∀ q, (stack initial).Contains q → v.mem.canRead q 1 = true)
  recordText : ∀ k rec s, Selected r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] →
      ∀ q, (Discv5.Requirements.ResultRecord.ARM64.codeExtent (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s))).Contains q → code q
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

theorem PackHost.join {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))}
    (o : Start l i r code initial)
    (h : PackHost o.space.inner.valid r c initial) :
    Entry r c initial :=
  ⟨⟨o, h.idMap, h.totalMap, h.listMap, h.recordMap, h.copyMap, h.totalRead, h.listRead, h.beginRead, h.testRead, h.recordRead, h.copyRead, h.nextRead, h.replyRead, h.selector, h.replyMap, h.exit⟩, h.recordText, h.fetch, h.data⟩

end Discv5.NodesSend.ARM64
