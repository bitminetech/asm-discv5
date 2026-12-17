import ImportedProofs.Discv5NodesSend.X86_64After

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open PacketEncode.X86_64 (fixedRegs)

variable {k : Nat} {a : Id}

theorem Written.next (o : Start l i r code initial) (w : Written l r code initial k a s) :
    Replay initial.rip (continuation initial) s (nextTrace initial.rip) (nextLoop initial.rip s) ∧
    Here l r code initial (k+1) a 21 (nextLoop initial.rip s) := by
  have same (q) (hit : code q) : (byteView s.mem).read8 q = (byteView initial.mem).read8 q := by
    obtain ⟨f,m,z⟩ := o.space.text (.inl hit)
    exact (w.frame q f m z).trans (o.save _ f (o.space.separate _ hit))
  have cur : Cursor initial 29 s := ⟨w.pc,w.live,o.loaded (s := s) same⟩
  have run := next_loop o.entry cur o.loopValid
  have idx := (congrArg (fun v => v + 1#64) w.lo).trans (next_index r k)
  exact ⟨run.1,⟨w.work,idx,w.hi,w.ptr,w.fixed,w.frame,w.stored⟩,rfl,w.sp,w.live,w.df⟩

end Discv5.NodesSend.X86_64
