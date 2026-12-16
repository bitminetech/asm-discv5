import ImportedProofs.Discv5OnPing.X86_64Reject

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

open Discv5.PacketEncode.X86_64 (fixedRegs)

structure Writing (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Cpu) (j : Site) (a : Id) (s : Cpu) : Prop where
  pc : s.rip = sitePC initial.rip j
  sp : s.regs.rsp = (stack initial).base
  work : s.regs.r15 = l.scratch.base
  endpoint : s.regs.rbx = sender l
  fixed : fixedRegs s = fixedRegs initial
  live : s.ms = none
  df : s.flags.df = false
  ptr : s.regs.rax = atField l a.length
  frame : PartialFrame l code r (byteView (frameState initial).mem) (byteView s.mem)
  stored : Stored (byteView s.mem) l a

structure Prepared (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Cpu) (j : Site) (a : Id) (s : Cpu) : Prop where
  back : s.mem.readSize .q s.regs.rsp = sitePC initial.rip j
  work : s.regs.r15 = l.scratch.base
  endpoint : s.regs.rbx = sender l
  fixed : fixedRegs s = fixedRegs initial
  frame : PartialFrame l code r (byteView (frameState initial).mem) (byteView s.mem)
  stored : Stored (byteView s.mem) l a

variable {j : Site} {a : Id}

namespace Writing
variable (w : Writing l r code initial j a s) (o : Start l i r code initial)
include w o

theorem stable_data : Reply.Stable l (byteView initial.mem) (byteView s.mem) :=
  stable o.space o.save w.frame

theorem source : Source (byteView s.mem) l r := o.source.keep (w.stable_data o)

theorem input : Reply.Before (byteView s.mem) l i :=
  OnTalkReq.before o.space.inner.valid o.input (w.stable_data o)

theorem text (q) (hit : code q) : (byteView s.mem).read8 q = (byteView initial.mem).read8 q := by
  obtain ⟨f,m,z⟩ := o.space.text (.inl hit)
  exact (w.frame q f m z).trans (o.save _ f (o.space.separate _ hit))

theorem cursor : Cursor initial j s :=
  ⟨w.pc,w.live,o.loaded (s := s) (w.text o)⟩

end Writing

end Discv5.OnPing.X86_64
