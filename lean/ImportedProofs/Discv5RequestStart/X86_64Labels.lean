import ImportedProofs.Discv5RequestStart.X86_64Number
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

theorem Pinned.kind_store (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.rip 34) s)
    (guard : Guard initial s)
    (_host : True) :
    Replay initial.rip (continuation initial) s (typedTrace initial.rip (record l j.val).base)
      (typed initial.rip (record l j.val).base a.kind s) ∧
    Classified l code j a.kind (byteView s.mem) (byteView (typed initial.rip (record l j.val).base a.kind s).mem) ∧
    Pinned l a code initial j.val (sitePC initial.rip 41) (typed initial.rip (record l j.val).base a.kind s) := by
  have patch := kind_patch (l := l) (j := j) (code := code) initial.rip a.kind s
  have loan := (patch.result o.space).1.text o.space (record_inside o.space.valid j.isLt)
  refine ⟨?_,patch,?_⟩
  · exact (typed_run o.entry (h.cursor o guard) h.slot h.kind
      (o.gap j 124 1 (by decide) (by decide))
      (o.gap j 125 1 (by decide) (by decide))
      (o.gap j 126 1 (by decide) (by decide))
      (o.gap j 127 1 (by decide) (by decide))).1
  · exact ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame.trans loan,h.peer,h.kind,h.count,h.dist⟩

theorem Pinned.distances_store (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.rip 44) s)
    (guard : Guard initial s)
    (_host : True) :
    Replay initial.rip (continuation initial) s (packedTrace initial.rip (record l j.val).base)
      (packed initial.rip (record l j.val).base a.count a.distances s) ∧
    Distances l code j a.count a.distances (byteView s.mem) (byteView (packed initial.rip (record l j.val).base a.count a.distances s).mem) ∧
    Pinned l a code initial j.val (sitePC initial.rip 49) (packed initial.rip (record l j.val).base a.count a.distances s) := by
  have patch := distances_patch (l := l) (j := j) (code := code) initial.rip a.count a.distances s
  have loan := (patch.result o.space).1.text o.space (record_inside o.space.valid j.isLt)
  refine ⟨?_,patch,?_⟩
  · exact (packed_run o.entry (h.cursor o guard) h.slot h.count h.dist
      (o.gap j 136 1 (by decide) (by decide))
      (o.gap j 140 4 (by decide) (by decide))
      (o.gap j 144 2 (by decide) (by decide))).1
  · exact ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame.trans loan,h.peer,h.kind,h.count,h.dist⟩


end Discv5.RequestStart.X86_64
