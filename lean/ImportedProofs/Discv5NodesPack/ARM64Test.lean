import ImportedProofs.Discv5NodesPack.ARM64Enter

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

theorem Storage.copy (w : Storage l code initial r i s)
    (eq : t.mem = s.mem) : Storage l code initial r i t := by
  have e : t.mem = s.mem := by rw [eq]
  exact ⟨by rw [e]; exact w.inputs,by rw [e]; exact w.text,by rw [e]; exact w.saved⟩

theorem Here.rest (w : Here l code initial flag r i (ix r (width r)) (num (n+1)) 13 s) :
    Here l code initial flag (NodesPack.rest r) i (NodesPack.rest r).lo (num (n+1)) 13 s := by
  have h := w.regs
  have lim := h.limit
  rw [← rest_hi r] at lim
  exact ⟨w.pc,⟨h.work,h.idx,lim,h.mode,h.total,h.packets,h.fixed,h.sp,h.live⟩,
    w.mem.inputs.rest,w.mem.text,w.mem.saved⟩

theorem Group.select (o : Start l I R flag code initial) (w : Group l code initial flag r i k n 15 s)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) :
    Replay initial.pc (continuation initial) s (selectTrace initial.pc) (tested initial.pc (ix r k) r.hi s) ∧
    Group l code initial flag r i k n (loopTarget (ix r k) r.hi) (tested initial.pc (ix r k) r.hi s) := by
  have h := w.here.regs
  have path := select_run o.entry (w.here.cursor o g) h.idx h.limit
  exact ⟨path.1,⟨path.2.pc,⟨h.work,
    h.idx,
    h.limit,
    h.mode,
    h.total,
    h.packets,
    h.fixed,
    h.sp,
    h.live⟩,
    w.here.mem.copy rfl⟩,w.start,w.used⟩

theorem Here.repeat (o : Start l I R flag code initial) (w : Here l code initial flag r i (ix r (width r)) (num n) 36 s)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) :
    Replay initial.pc (continuation initial) s (repeatTrace initial.pc) (retested initial.pc (ix r (width r)) r.hi s) ∧
    Here l code initial flag r i (ix r (width r)) (num n) (repeatTarget (ix r (width r)) r.hi) (retested initial.pc (ix r (width r)) r.hi s) := by
  have h := w.regs
  have path := repeat_run o.entry (w.cursor o g) h.idx h.limit
  exact ⟨path.1,path.2.pc,⟨h.work,
    h.idx,
    h.limit,
    h.mode,
    h.total,
    h.packets,
    h.fixed,
    h.sp,
    h.live⟩,
    w.mem.copy rfl⟩

end Discv5.NodesPack.ARM64
