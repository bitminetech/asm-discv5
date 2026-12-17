import ImportedProofs.Discv5RequestStart.ARM64Clock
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

theorem Pinned.number {prev : Address} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.pc 33) s)
    (guard : Guard initial s)
    (host : (s.mem.canRead (l.scratch.base+8) 8 = true ∧ s.mem.canRead (l.state+176) 8 = true ∧
      s.mem.canWrite (l.state+176) 8 = true ∧ s.mem.canWrite ((record l j.val).base+104) 8 = true))
    (root : s.mem.read64 (l.scratch.base+8) = l.state)
    (count : s.mem.read64 (l.state+176) = prev) :
    Replay initial.pc (continuation initial) s (idTrace initial.pc l.scratch.base l.state (record l j.val).base)
      (tagged initial.pc l.state (record l j.val).base prev s) ∧
    Tagged l code j (prev+1) s.mem (tagged initial.pc l.state (record l j.val).base prev s).mem ∧
    Pinned l a code initial j.val (sitePC initial.pc 38) (tagged initial.pc l.state (record l j.val).base prev s) := by
  have patch := tag_patch (l := l) (j := j) (code := code) initial.pc prev s
  have loan := (patch.result o.space).1.text o.space
  refine ⟨?_,patch,?_⟩
  · obtain ⟨read,get,write,allow⟩ := host
    exact (id_run o.entry (h.cursor o guard) h.work h.slot
      read root get count write allow
      (o.away (counter_inside o.space.valid)) (o.gap j 104 8 (by decide) (by decide))).1
  · exact ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame.trans loan,h.peer,h.kind,h.count,h.dist⟩


end Discv5.RequestStart.ARM64
