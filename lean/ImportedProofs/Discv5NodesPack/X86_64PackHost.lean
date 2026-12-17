import ImportedProofs.Discv5NodesPack.X86_64ReadRule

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

open SendMessage (Covers Every)

structure PackHost (auth : MsgFinish.X86_64.Authority) (v : l.Valid i) (r : Request) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) : Prop where
  exitValid : canonical (sitePC initial.rip 32) = true
  loopValid : canonical (sitePC initial.rip 21) = true
  image : ∀ a, (callerCode initial).Contains a → code a
  child : ∀ k, canonical (childPC initial.rip k) = true
  back : canonical (continuation initial) = true
  ownImage : ImageLoaded initial.rip initial.mem
  codeValid : (callerCode initial).Valid
  returnOutside : ¬(callerCode initial).Contains (continuation initial)
  idMap : ReqidOut.X86_64.TalkMapping (access auth) (first initial) code
  totalMap : ∀ s, Identified l r initial s →
    ScalarMapping auth (scalarCall initial.rip s) code
  listMap : ∀ s, Counted l r initial s →
    HeaderMapping auth (headerCall initial.rip s) code
  recordMap : ∀ k rec s, Selected r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] → RecordMapping auth (recordCall initial.rip (picked initial.rip rec.selector s))
  copyMap : ∀ k rec s, Borrowed l r initial k rec s →
    ∀ fit : k < r.records.length, rec = r.records[k] → CopyMapping auth (copyCall initial.rip s) code
  replyMap : ∀ s, Selected r initial r.records.length s →
    Reply.X86_64.TalkHost auth v c (replyCall initial.rip s)
  recordText : ∀ k rec s, Selected r initial k s →
    ∀ fit : k < r.records.length, rec = r.records[k] →
      ∀ q, (Discv5.Requirements.ResultRecord.X86_64.codeExtent (recordCall initial.rip (picked initial.rip rec.selector s))).Contains q → code q
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q

theorem PackHost.join {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))}
    (o : Start l i r code initial)
    (h : PackHost auth o.space.inner.valid r c initial) :
    Entry auth r c initial :=
  ⟨⟨o, h.idMap, h.totalMap, h.listMap, h.recordMap, h.copyMap, h.replyMap⟩, h.recordText, h.fetch, h.data⟩

end Discv5.NodesSend.X86_64
