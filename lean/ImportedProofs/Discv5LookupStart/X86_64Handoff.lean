import ImportedProofs.Discv5LookupStart.X86_64Pass
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open Bucket.X86_64 (read_write_word writeN_outside)

theorem pushed_link {q : Address} (o : Start l i book d code initial) (h : Pinned l code initial q s)
    (next : Address) :
    Setup l code (byteView s.mem) (byteView (s.mem.writeSize .q (s.regs.rsp-8#64) next)) := by
  have area := o.envelope.link_inside o.arch
  intro z protect
  apply writeN_outside s.mem (s.regs.rsp-8#64) z next 8
  intro k hk eq
  have free : ¬ (LookupAdvance.outer l).Contains z := by
    rcases protect with text | data
    · exact o.envelope.child.separate _ text
    · exact (LookupAdvance.data_region o.space data).2.1
  apply free
  apply area.2
  rw [eq,h.sp]
  exact mem_byte area.1 hk

structure DoneArgs (l : Layout) (initial : Cpu) (s : Cpu) : Prop where
  first : s.regs.rdi = l.scratch.base
  second : s.regs.rsi = (source initial)
  third : s.regs.rdx = 0

theorem emit_handoff (o : Start l i book d code initial) (h : Pinned l code initial (sitePC initial.rip 17) s) :
    let u := emit_doneCall initial.rip s
    Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 21) ∧
      DoneArgs l initial u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,congrArg (· - 8#64) h.sp,h.live,
    read_write_word _ _ _,pushed_link o h _⟩,⟨h.work,h.target,rfl⟩⟩

structure ZeroArgs (l : Layout) (k : Fin 4) (s : Cpu) : Prop where
  first : s.regs.rdi = (lookupArea l k).base
  second : s.regs.rsi = 1848

theorem zero_handoff (o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.rip 22) s) :
    let u := zeroCall initial.rip s
    Handoff l code s u (childPC initial.rip .zero) (sitePC initial.rip 25) ∧
      ZeroArgs l k u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,congrArg (· - 8#64) h.sp,h.live,
    read_write_word _ _ _,pushed_link o h.toPinned _⟩,⟨h.loc,rfl⟩⟩

structure CopyArgs (l : Layout) (k : Fin 4) (initial : Cpu) (s : Cpu) : Prop where
  first : s.regs.rdi = (lookupArea l k).base
  second : s.regs.rsi = (source initial)
  third : s.regs.rdx = 32

theorem copy_handoff (o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.rip 25) s) :
    let u := copyCall initial.rip s
    Handoff l code s u (childPC initial.rip .copy) (sitePC initial.rip 29) ∧
      CopyArgs l k initial u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,congrArg (· - 8#64) h.sp,h.live,
    read_write_word _ _ _,pushed_link o h.toPinned _⟩,⟨h.loc,h.target,rfl⟩⟩

structure InsertArgs (l : Layout) (k : Fin 4) (n : Nat) (s : Cpu) : Prop where
  first : s.regs.rdi = l.scratch.base
  second : s.regs.rsi = (lookupArea l k).base
  third : s.regs.rdx = (memberArea l n).base

theorem insert_handoff (o : Start l i book d code initial) (h : Scan l code initial k n (sitePC initial.rip 35) s) :
    let u := candidate_insertCall initial.rip s
    Handoff l code s u (childPC initial.rip .candidate_insert) (sitePC initial.rip 39) ∧
      InsertArgs l k n u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,congrArg (· - 8#64) h.sp,h.live,
    read_write_word _ _ _,pushed_link o h.toPinned _⟩,⟨h.work,h.loc,h.node⟩⟩

structure LaunchArgs (l : Layout) (k : Fin 4) (s : Cpu) : Prop where
  first : s.regs.rdi = l.scratch.base
  second : s.regs.rsi = (lookupArea l k).base

theorem launch_handoff (o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.rip 42) s) :
    let u := lookup_advanceCall initial.rip s
    Handoff l code s u (childPC initial.rip .lookup_advance) (sitePC initial.rip 45) ∧
      LaunchArgs l k u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,congrArg (· - 8#64) h.sp,h.live,
    read_write_word _ _ _,pushed_link o h.toPinned _⟩,⟨h.work,h.loc⟩⟩

end Discv5.LookupStart.X86_64
