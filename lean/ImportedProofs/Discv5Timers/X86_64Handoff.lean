import ImportedProofs.Discv5Timers.Loans
import ImportedProofs.Discv5Timers.X86_64Start

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}



theorem Start.loaded (o : Start l i b allocated code initial)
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

open Bucket.X86_64 (read_write_word writeN_outside)

theorem pushed_link (o : Start l i b allocated code initial) (sp : s.regs.rsp = top l)
    (next : Address) :
    Setup l code (byteView s.mem) (byteView (s.mem.writeSize .q (s.regs.rsp-8#64) next)) := by
  intro z protect
  apply writeN_outside s.mem (s.regs.rsp-8#64) z next 8
  intro k hk eq
  obtain ⟨_,data⟩ := o.context
  apply o.envelope.link_free data.space o.arch protect
  rw [eq,sp]
  exact in_word (o.envelope.link_inside o.arch).1 hk

theorem df (o : Start l i b allocated code initial) (eq : fixedRegs s = fixedRegs initial) :
    s.flags.df = false := by
  simp only [fixedRegs,Crypto.X86_64.platformState,Prod.mk.injEq] at eq
  exact eq.2.2.2.2.2.trans o.direction

structure PreservedRegs (s t : Cpu) : Prop where
  ptr : t.regs.rbx = s.regs.rbx
  slot : t.regs.rbp = s.regs.rbp
  count : t.regs.r12 = s.regs.r12
  clock : t.regs.r13 = s.regs.r13
  winner : t.regs.r14 = s.regs.r14
  work : t.regs.r15 = s.regs.r15

structure AtChild (l : Layout) (u : Cpu) : Prop where
  sp : u.regs.rsp = (top l - 8#64)
  live : u.ms = none
  direction : u.flags.df = false

structure Handoff (l : Layout) (code : Address → Prop) (initial s u : Cpu)
    (target back : Address) : Prop extends AtChild l u where
  pc : u.rip = target
  back : continuation u = back
  setup : Setup l code (byteView s.mem) (byteView u.mem)
  saved : PreservedRegs s u
  fixed : fixedRegs u = fixedRegs initial

variable {target back : Word}

theorem Handoff.resume {next : Op} (o : Start l i b allocated code initial) (h : Pinned l i code initial op s)
    (call : Handoff l code initial s u target (sitePC initial.rip (position next)))
    (ret : Returned u t)
    (save : Retained l code (byteView u.mem) (byteView t.mem)) :
    Pinned l i code initial next t ∧ PreservedRegs s t := by
  have frame : Retained l code (byteView (frameState initial).mem) (byteView t.mem) :=
    fun q hit => (save q hit).trans ((call.setup q (.inl hit)).trans (h.frame q hit))
  have kept : PreservedRegs s t :=
    ⟨(ret.saved.1).trans call.saved.ptr,
     (ret.saved.2.1).trans call.saved.slot,
     (ret.saved.2.2.1).trans call.saved.count,
     (ret.saved.2.2.2.1).trans call.saved.clock,
     (ret.saved.2.2.2.2.1).trans call.saved.winner,
     (ret.saved.2.2.2.2.2).trans call.saved.work⟩
  have loaded := o.loaded (s := t) (fun q hit => (frame q (.inl hit)).trans (o.text q hit))
  refine ⟨⟨⟨ret.pc.trans call.back,ret.running,loaded⟩,
    ?_,kept.work.trans h.work,ret.fixed.trans call.fixed,
    frame,kept.ptr.trans h.ptr,kept.clock.trans h.clock⟩,kept⟩
  rw [ret.sp,call.sp,BitVec.sub_add_cancel]

end Discv5.Timers.X86_64
