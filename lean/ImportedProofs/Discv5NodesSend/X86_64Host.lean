import ImportedProofs.Discv5OnTalkReq.X86_64Host
import ImportedProofs.Discv5NodesSend.X86_64Identifier
import ImportedProofs.Discv5NodesSend.X86_64Encode
import ImportedProofs.Discv5NodesSend.X86_64Next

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

open PacketEncode.X86_64 (fixedRegs)

structure Parameters (l : Layout) (r : Request) (dest ret : Address) (s : Cpu) : Prop where
  pc : s.rip = dest
  link : continuation s = ret
  sp : s.regs.rsp = level l
  work : s.regs.rdi = l.scratch.base
  kind : s.regs.rsi = 4
  last : s.regs.rdx = ((Reply.payload l).base + BitVec.ofNat 64 (response r).payload.length)
  live : s.ms = none
  df : s.flags.df = false

theorem Here.reply (o : Start l i r code initial)
    (w : Here l r code initial r.records.length (response r).payload 32 s) :
    Replay initial.rip (continuation initial) s (replyEvents initial.rip (stack initial).base) (replyCall initial.rip s) ∧
    Parameters l r (childPC initial.rip .reply) (sitePC initial.rip 36) (replyCall initial.rip s) ∧
    fixedRegs (replyCall initial.rip s) = fixedRegs initial ∧
    KeptBytes l i r code (byteView initial.mem) (byteView (frameState initial).mem) (byteView (replyCall initial.rip s).mem) := by
  have path := reply_call o.entry (w.cursor o) (o.child .reply)
  rw [w.sp] at path
  have same : CallFrame l code (byteView s.mem) (byteView (replyCall initial.rip s).mem) := by
    apply call_frame o.space o.arch s.mem (s.regs.rsp-8) (sitePC initial.rip 36)
    rw [w.sp]; exact o.sp
  exact ⟨path,⟨rfl,Bucket.X86_64.read_write_word _ _ _,
    (congrArg (fun z => z-8#64) w.sp).trans o.sp,w.work,rfl,w.ptr,w.live,w.df⟩,
    w.fixed,retained o.space o.input o.save (w.frame.trans same.partial)
      (same.stored o.space (Nat.le_refl _) w.stored)⟩

variable {dest ret : Address} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))}

theorem establish (g : Space l i r code) (a : l.isa = .x86_64)
    (u : Parameters l r dest ret s)
    (input : Reply.Before (byteView s.mem) l i)
    (fields : Copy.ARM64.readBytes (byteView s.mem) (Reply.payload l).base
      (response r).payload.length = (response r).payload)
    (m : Reply.X86_64.TalkHost auth g.inner.valid c s) :
    Reply.X86_64.Entry auth (response r) c s := by
  have width : (Reply.upper l).bytes = 64 := by rw [Reply.upper,a]
  have top : s.regs.rsp = level l := u.sp
  have low : 56 ≤ s.regs.rsp.toNat := by rw [top,g.level_nat,width]; omega
  have stackEq : (Reply.X86_64.stack s).base - 8#64 = l.sp := by
    change s.regs.rsp - 56#64 - 8#64 = l.sp
    rw [top,level,width,BitVec.sub_sub]
    exact BitVec.add_sub_cancel _ 64#64
  have sep : (Reply.X86_64.stack s).Disjoint (Reply.X86_64.callerCode s) := by
    intro q hit text
    apply (g.inner.text q (m.image q text)).1
    have up := g.inner.upper_base
    have n : l.linkBytes = 8 := by rw [Layout.linkBytes,a]; rfl
    change (s.regs.rsp - 56#64).toNat ≤ q.toNat ∧
      q.toNat < (s.regs.rsp - 56#64).toNat + 56 at hit
    have start : (s.regs.rsp - 56#64).toNat = s.regs.rsp.toNat - 56 :=
      BitVec.toNat_sub_of_le low
    rw [top,g.level_nat,width] at start
    rw [top] at hit
    unfold Crypto.Baseline.Region.Contains
    omega
  have save : Reply.X86_64.SaveEntry s :=
    ⟨u.live,m.ownImage,m.codeValid,low,sep,m.returnOutside⟩
  have origin : Reply.X86_64.Start l i (response r) (loan l code) s :=
    ⟨g.inner,save,a,stackEq,u.work,u.kind,u.last,input,fields,m.image,u.df,m.child,m.back⟩
  exact ⟨⟨origin,m.finish,m.target,m.returnPC,m.host,m.text,m.stack,m.returnPCAllowed⟩⟩

end Discv5.NodesSend.X86_64
