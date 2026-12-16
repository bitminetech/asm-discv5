import ImportedProofs.Discv5OnTalkReq.X86_64Second

namespace Discv5.Reply.X86_64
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

/-- Loader mappings and platform grants for Reply and the calls it makes. -/
structure TalkHost (auth : MsgFinish.X86_64.Authority) (v : l.Valid i) (c : SendMessage.X86_64.Context l i (loan l code)) (initial : Cpu) : Prop where
  ownImage : ImageLoaded initial.rip initial.mem
  codeValid : (callerCode initial).Valid
  returnOutside : ¬(callerCode initial).Contains (continuation initial)
  image : ∀ a, (callerCode initial).Contains a → code a
  direction : initial.flags.df = false
  child : ∀ k, canonical (childPC initial.rip k) = true
  back : canonical (continuation initial) = true
  finish : MsgFinish.X86_64.ReplyMapping auth (first initial) code
  target : c.base = childPC initial.rip .send
  returnPC : c.stop = (sitePC initial.rip 13)
  host : ∀ t xs, MsgFinish.X86_64.Completed (first initial) t xs →
    SendMessage.X86_64.ReplyHost v c (sendCall initial.rip t)
  text : ∀ q, (callerCode initial).Contains q → auth.executable q ∧ X86.canonical q = true
  stack : ∀ q, (upper l).Contains q ∨ l.stack.Contains q →
    auth.readable q ∧ auth.writable q ∧ X86.canonical q = true
  returnPCAllowed : auth.executable (continuation initial)

end Discv5.Reply.X86_64

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {dest ret : Address} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))}

theorem establish (g : Space l i id code) (a : l.isa = .x86_64)
    (u : Parameters l id dest ret s)
    (input : Reply.Before (byteView s.mem) l i)
    (fields : Copy.ARM64.readBytes (byteView s.mem) (Reply.payload l).base
      (response id).payload.length = (response id).payload)
    (m : Reply.X86_64.TalkHost auth g.inner.valid c s) :
    Reply.X86_64.Entry auth (response id) c s := by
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
  have origin : Reply.X86_64.Start l i (response id) (loan l code) s :=
    ⟨g.inner,save,a,stackEq,u.work,u.kind,u.last,input,fields,m.image,u.df,m.child,m.back⟩
  exact ⟨⟨origin,m.finish,m.target,m.returnPC,m.host,m.text,m.stack,m.returnPCAllowed⟩⟩

end Discv5.OnTalkReq.X86_64
