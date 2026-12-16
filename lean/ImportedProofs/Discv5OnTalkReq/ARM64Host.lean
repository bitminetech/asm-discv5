import ImportedProofs.Discv5OnTalkReq.ARM64Second

namespace Discv5.Reply.ARM64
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

/-- Loader mappings and platform grants for Reply and the calls it makes. -/
structure TalkHost (v : l.Valid i) (c : SendMessage.ARM64.Context l i (loan l code)) (initial : State) : Prop where
  callerImage : ImageLoaded initial.pc initial.mem
  callerCodeValid : (callerCode initial).Valid
  stackWrite : initial.mem.canWrite (stack initial).base 96 = true
  continuationSeparate : ¬(callerCode initial).Contains (continuation initial)
  image : ∀ a, (callerCode initial).Contains a → code a
  finish : MsgFinish.ARM64.ReplyMapping (first initial) code
  target : c.base = childPC initial.pc .send
  returnPC : c.stop = (sitePC initial.pc 13)
  host : ∀ t xs, MsgFinish.ARM64.Completed (first initial) t xs →
    SendMessage.ARM64.ReplyHost v c (sendCall initial.pc t)
  exec : ∀ t xs, MsgFinish.ARM64.Completed (first initial) t xs →
    ∀ j : Site, t.mem.canExec (sitePC initial.pc j) 4 = true
  exit : ∀ t xs, MsgFinish.ARM64.Completed (first initial) t xs →
    ∀ ys u, SendMessage.ARM64.Execution c (sendCall initial.pc t) ys u →
    (∀ j : Site, u.mem.canExec (sitePC initial.pc j) 4 = true) ∧
    (∀ q, (stack initial).Contains q → u.mem.canRead q 1 = true)
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

end Discv5.Reply.ARM64

namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : State}

variable {dest ret : Address} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))}

theorem establish (g : Space l i id code) (a : l.isa = .arm64)
    (u : Parameters l id dest ret s)
    (input : Reply.Before s.mem l i)
    (fields : Copy.ARM64.readBytes s.mem (Reply.payload l).base
      (response id).payload.length = (response id).payload)
    (m : Reply.ARM64.TalkHost g.inner.valid c s) :
    Reply.ARM64.Entry (response id) c s := by
  have width : (Reply.upper l).bytes = 96 := by rw [Reply.upper,a]
  have top : s.sp = level l := u.sp
  have low : 96 ≤ s.sp.toNat := by rw [top,g.level_nat,width]; omega
  have stackEq : (Bucket.ARM64.stack s).base = l.sp := by
    change s.sp - 96#64 = l.sp
    rw [top,level,width]
    exact BitVec.add_sub_cancel _ 96#64
  have align : s.sp.toNat % 16 = 0 := by
    have h := g.inner.valid.stackAlign
    have n : l.linkBytes = 0 := by rw [Layout.linkBytes,a]; rfl
    rw [top,g.level_nat,width]
    omega
  have sep : (Bucket.ARM64.stack s).Disjoint (Reply.ARM64.callerCode s) := by
    intro q hit text
    apply (g.inner.text q (m.image q text)).1
    have up := g.inner.upper_base
    have n : l.linkBytes = 0 := by rw [Layout.linkBytes,a]; rfl
    change (s.sp - 96#64).toNat ≤ q.toNat ∧
      q.toNat < (s.sp - 96#64).toNat + 96 at hit
    have start : (s.sp - 96#64).toNat = s.sp.toNat - 96 :=
      BitVec.toNat_sub_of_le low
    rw [top,g.level_nat,width] at start
    rw [top] at hit
    unfold Crypto.Baseline.Region.Contains
    omega
  have save : Reply.ARM64.SaveEntry s :=
    ⟨u.live,m.callerImage,m.callerCodeValid,low,align,m.stackWrite,sep,m.continuationSeparate⟩
  have origin : Reply.ARM64.Start l i (response id) (loan l code) s :=
    ⟨g.inner,save,a,stackEq,u.work,u.kind,u.last,input,fields,m.image⟩
  exact ⟨⟨origin,m.finish,m.target,m.returnPC,m.host,m.exec,m.exit⟩,m.fetch,m.data⟩

end Discv5.OnTalkReq.ARM64
