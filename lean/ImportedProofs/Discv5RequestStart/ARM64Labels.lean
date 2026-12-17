import ImportedProofs.Discv5RequestStart.ARM64Images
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

theorem Pinned.kind_store (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.pc 38) s)
    (guard : Guard initial s)
    (host : (s.mem.canWrite ((record l j.val).base+124) 1 = true ∧
      s.mem.canWrite ((record l j.val).base+125) 1 = true ∧
      s.mem.canWrite ((record l j.val).base+126) 1 = true ∧
      s.mem.canWrite ((record l j.val).base+127) 1 = true)) :
    Replay initial.pc (continuation initial) s (typedTrace initial.pc (record l j.val).base)
      (typed initial.pc (record l j.val).base a.kind s) ∧
    Classified l code j a.kind s.mem (typed initial.pc (record l j.val).base a.kind s).mem ∧
    Pinned l a code initial j.val (sitePC initial.pc 45) (typed initial.pc (record l j.val).base a.kind s) := by
  have patch := kind_patch (l := l) (j := j) (code := code) initial.pc a.kind s
  have loan := (patch.result o.space).1.text o.space (record_inside o.space.valid j.isLt)
  refine ⟨?_,patch,?_⟩
  · obtain ⟨w0,w1,w2,w3⟩ := host
    exact (typed_run o.entry (h.cursor o guard) h.slot h.kind
      w0 w1 w2 w3 (h.typed_loaded o guard)).1
  · exact ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame.trans loan,h.peer,h.kind,h.count,h.dist⟩

theorem Pinned.distances_store (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.pc 48) s)
    (guard : Guard initial s)
    (host : (s.mem.canWrite ((record l j.val).base+136) 1 = true ∧
      s.mem.canWrite ((record l j.val).base+140) 4 = true ∧
      s.mem.canWrite ((record l j.val).base+144) 2 = true)) :
    Replay initial.pc (continuation initial) s (packedTrace initial.pc (record l j.val).base)
      (packed initial.pc (record l j.val).base a.count a.distances s) ∧
    Distances l code j a.count a.distances s.mem (packed initial.pc (record l j.val).base a.count a.distances s).mem ∧
    Pinned l a code initial j.val (sitePC initial.pc 52) (packed initial.pc (record l j.val).base a.count a.distances s) := by
  have patch := distances_patch (l := l) (j := j) (code := code) initial.pc a.count a.distances s
  have loan := (patch.result o.space).1.text o.space (record_inside o.space.valid j.isLt)
  refine ⟨?_,patch,?_⟩
  · obtain ⟨w0,w1,w2⟩ := host
    exact (packed_run o.entry (h.cursor o guard) h.slot h.count h.dist
      w0 w1 w2 (h.packed_loaded o guard)).1
  · exact ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame.trans loan,h.peer,h.kind,h.count,h.dist⟩


end Discv5.RequestStart.ARM64
