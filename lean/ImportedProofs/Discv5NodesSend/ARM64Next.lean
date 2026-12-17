import ImportedProofs.Discv5NodesSend.ARM64After

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open PacketEncode.ARM64 (fixedRegs)

variable {k : Nat} {a : Id}

theorem Written.next (o : Start l i r code initial) (w : Written l r code initial k a s)
    (platform : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true) :
    Replay initial.pc (continuation initial) s (nextTrace initial.pc) (nextLoop initial.pc s) ∧
    Here l r code initial (k+1) a 19 (nextLoop initial.pc s) := by
  have same (q) (hit : code q) : s.mem.read8 q = initial.mem.read8 q := by
    obtain ⟨f,m,z⟩ := o.space.text (.inl hit)
    exact (w.frame q f m z).trans (o.save _ f (o.space.separate _ hit))
  have cur : Cursor initial 30 s := ⟨w.pc,w.live,o.loaded (s := s) same platform⟩
  have run := next_loop o.entry cur
  have idx := (congrArg (fun v => v + 1#64) w.lo).trans (next_index r k)
  exact ⟨run.1,⟨w.work,idx,w.hi,w.ptr,w.fixed,w.frame,w.stored⟩,rfl,w.sp,w.live⟩

end Discv5.NodesSend.ARM64
