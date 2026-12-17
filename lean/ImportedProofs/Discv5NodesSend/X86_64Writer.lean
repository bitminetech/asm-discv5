import ImportedProofs.Discv5NodesSend.Borrow
import ImportedProofs.Discv5NodesSend.X86_64Append
import ImportedProofs.Discv5NodesSend.X86_64Prefix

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

open Discv5.Bucket.X86_64 (writeN_outside read_write_word)

theorem call_frame (g : Space l i r code) (arch : l.isa = .x86_64)
    (m : Mem) (addr value : Address) (eq : addr = level l) :
    CallFrame l code (byteView m) (byteView (m.writeSize .q addr value)) := by
  intro q _ free
  apply writeN_outside _ _ _ _ 8
  intro j hj hit
  apply free
  left
  rw [hit,eq]
  apply return_in g arch
  apply Bucket.X86_64.offset_in _ hj
  change (level l).toNat + 8 ≤ 2^64
  have hi := g.top
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,arch]; rfl
  rw [g.level_nat]
  omega

namespace Start
variable (o : Start l i r code initial)
include o

theorem called_frame : CallFrame l code (byteView (frameState initial).mem) (byteView (first initial).mem) :=
  call_frame o.space o.arch (frameState initial).mem ((frameState initial).regs.rsp-8)
    (sitePC initial.rip 13) ((congrArg (fun z => z-8#64) (setup_cursor initial).2.1).trans o.sp)

end Start

theorem Start.loaded (o : Start l i r code initial)
    (same : ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q)
    : ImageLoaded initial.rip s.mem := by
  unfold ImageLoaded
  have loaded := o.entry.ownImage
  unfold ImageLoaded at loaded
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro j fit
  exact congrArg UInt8.ofBitVec
    (same _ (o.image _ (Bucket.X86_64.offset_in o.entry.codeValid (List.mem_range.mp fit))))

open Discv5.PacketEncode.X86_64 (fixedRegs)

structure Writing (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Cpu) (j : Site) (a : Id) (s : Cpu) : Prop where
  pc : s.rip = sitePC initial.rip j
  sp : s.regs.rsp = (stack initial).base
  work : s.regs.r15 = l.scratch.base
  lo : s.regs.rbx = r.lo
  hi : s.regs.rbp = r.hi
  total : s.regs.r12 = r.total
  size : s.regs.r13 = r.size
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
  lo : s.regs.rbx = r.lo
  hi : s.regs.rbp = r.hi
  total : s.regs.r12 = r.total
  size : s.regs.r13 = r.size
  fixed : fixedRegs s = fixedRegs initial
  frame : PartialFrame l code r (byteView (frameState initial).mem) (byteView s.mem)
  stored : Stored (byteView s.mem) l a

variable {j : Site} {a : Id}

namespace Writing
variable (w : Writing l r code initial j a s) (o : Start l i r code initial)
include w o

theorem stable_data : Reply.Stable l (byteView initial.mem) (byteView s.mem) :=
  stable o.space o.save w.frame

theorem source : Source (byteView s.mem) l r := o.source.keep o.space o.save w.frame

theorem input : Reply.Before (byteView s.mem) l i :=
  OnTalkReq.before o.space.inner.valid o.input (w.stable_data o)

theorem text (q) (hit : code q) : (byteView s.mem).read8 q = (byteView initial.mem).read8 q := by
  obtain ⟨f,m,z⟩ := o.space.text (.inl hit)
  exact (w.frame q f m z).trans (o.save _ f (o.space.separate _ hit))

theorem cursor : Cursor initial j s :=
  ⟨w.pc,w.live,o.loaded (s := s) (w.text o)⟩

end Writing

end Discv5.NodesSend.X86_64
