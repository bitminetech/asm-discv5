import ImportedProofs.Discv5OnTalkReq.ARM64Host
import ImportedProofs.Discv5NodesSend.ARM64Identifier
import ImportedProofs.Discv5NodesSend.ARM64Encode
import ImportedProofs.Discv5NodesSend.ARM64Next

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

open PacketEncode.ARM64 (fixedRegs)

structure Parameters (l : Layout) (r : Request) (dest ret : Address) (s : State) : Prop where
  pc : s.pc = dest
  link : continuation s = ret
  sp : s.sp = level l
  work : s.readReg64 .x0 = l.scratch.base
  kind : s.readReg64 .x1 = 4
  last : s.readReg64 .x2 = ((Reply.payload l).base + BitVec.ofNat 64 (response r).payload.length)
  live : s.status = .Running

theorem Here.reply (o : Start l i r code initial)
    (w : Here l r code initial r.records.length (response r).payload 33 s)
    (g : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true) :
    Replay initial.pc (continuation initial) s (replyEvents initial.pc) (replyCall initial.pc s) ∧
    Parameters l r (childPC initial.pc .reply) (sitePC initial.pc 37) (replyCall initial.pc s) ∧
    fixedRegs (replyCall initial.pc s) = fixedRegs initial ∧
    KeptBytes l i r code initial.mem (pushed initial 6).mem (replyCall initial.pc s).mem := by
  exact ⟨reply_call o.entry (w.cursor o g),⟨rfl,rfl,w.sp,w.work,rfl,w.ptr,w.live⟩,
    w.fixed,retained o.space o.input o.save w.frame w.stored⟩

variable {dest ret : Address} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))}

theorem establish (g : Space l i r code) (a : l.isa = .arm64)
    (u : Parameters l r dest ret s)
    (input : Reply.Before s.mem l i)
    (fields : Copy.ARM64.readBytes s.mem (Reply.payload l).base
      (response r).payload.length = (response r).payload)
    (m : Reply.ARM64.TalkHost g.inner.valid c s) :
    Reply.ARM64.Entry (response r) c s := by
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
  have origin : Reply.ARM64.Start l i (response r) (loan l code) s :=
    ⟨g.inner,save,a,stackEq,u.work,u.kind,u.last,input,fields,m.image⟩
  exact ⟨⟨origin,m.finish,m.target,m.returnPC,m.host,m.exec,m.exit⟩,m.fetch,m.data⟩

end Discv5.NodesSend.ARM64
