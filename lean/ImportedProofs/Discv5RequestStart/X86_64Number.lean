import ImportedProofs.Discv5RequestStart.X86_64Clock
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

theorem Pinned.number {prev : Address} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.rip 29) s)
    (guard : Guard initial s)
    (_host : True)
    (root : (byteView s.mem).read64 (l.scratch.base+8) = l.state)
    (count : (byteView s.mem).read64 (l.state+176) = prev) :
    Replay initial.rip (continuation initial) s (idTrace initial.rip l.scratch.base l.state (record l j.val).base)
      (tagged initial.rip l.state (record l j.val).base prev s) ∧
    Tagged l code j (prev+1) (byteView s.mem) (byteView (tagged initial.rip l.state (record l j.val).base prev s).mem) ∧
    Pinned l a code initial j.val (sitePC initial.rip 34) (tagged initial.rip l.state (record l j.val).base prev s) := by
  have patch := tag_patch (l := l) (j := j) (code := code) initial.rip prev s
  have loan := (patch.result o.space).1.text o.space
  refine ⟨?_,patch,?_⟩
  · rw [← byteView_read64] at root count
    exact (id_run o.entry (h.cursor o guard) h.work h.slot
      root count
      (o.away (counter_inside o.space.valid)) (o.gap j 104 8 (by decide) (by decide))).1
  · exact ⟨rfl,h.sp,h.work,h.slot,h.fixed,h.live,h.frame.trans loan,h.peer,h.kind,h.count,h.dist⟩


end Discv5.RequestStart.X86_64
