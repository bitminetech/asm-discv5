import ImportedProofs.Discv5RequestStart.ARM64Access
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem Pinned.deadline {now : Address} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.pc 45) s)
    (guard : Guard initial s)
    (host : (s.mem.canRead (l.scratch.base+24) 8 = true ∧ s.mem.canWrite ((record l j.val).base+128) 8 = true))
    (time : s.mem.read64 (l.scratch.base+24) = now) :
    Replay initial.pc (continuation initial) s (deadlineTrace initial.pc l.scratch.base (record l j.val).base)
        (refreshed initial.pc (record l j.val).base now s) ∧
    Patch l code s.mem (refreshed initial.pc (record l j.val).base now s).mem j 128 8 (now+1000) ∧
    Pinned l a code initial j.val (sitePC initial.pc 48) (refreshed initial.pc (record l j.val).base now s) := by
  have patch := expiry_patch (l := l) (j := j) (code := code) initial.pc now s
  have edit := patch.change o.space (by decide) (by decide)
  have loan := edit.text o.space (record_inside o.space.valid j.isLt)
  refine ⟨?_,patch,?_⟩
  · exact (deadline_run o.entry (h.cursor o guard) h.work h.slot host.1 time host.2
      (o.gap j 128 8 (by decide) (by decide))).1
  · exact ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame.trans loan,h.peer,h.kind,h.count,h.dist⟩


end Discv5.RequestStart.ARM64
