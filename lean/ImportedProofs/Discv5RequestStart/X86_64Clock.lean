import ImportedProofs.Discv5RequestStart.X86_64Access
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem Pinned.deadline {now : Address} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.rip 41) s)
    (guard : Guard initial s)
    (_host : True)
    (time : (byteView s.mem).read64 (l.scratch.base+24) = now) :
    Replay initial.rip (continuation initial) s (deadlineTrace initial.rip l.scratch.base (record l j.val).base)
        (refreshed initial.rip (record l j.val).base now s) ∧
    Patch l code (byteView s.mem) (byteView (refreshed initial.rip (record l j.val).base now s).mem) j 128 8 (now+1000) ∧
    Pinned l a code initial j.val (sitePC initial.rip 44) (refreshed initial.rip (record l j.val).base now s) := by
  have patch := expiry_patch (l := l) (j := j) (code := code) initial.rip now s
  have edit := patch.change o.space (by decide) (by decide)
  have loan := edit.text o.space (record_inside o.space.valid j.isLt)
  refine ⟨?_,patch,?_⟩
  · rw [← byteView_read64] at time
    exact (deadline_run o.entry (h.cursor o guard) h.work h.slot time
      (o.gap j 128 8 (by decide) (by decide))).1
  · exact ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame.trans loan,h.peer,h.kind,h.count,h.dist⟩


end Discv5.RequestStart.X86_64
