import Proofs.Discv5ShellReceiveMacOSX86CallbackStack
import Proofs.Discv5ShellReceiveMacOSX86LinkedAmbient
import Proofs.Discv5ShellReceiveMacOSX86HandlerEdits

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.Bucket.X86_64 (read_write_word)
variable {q : Queue} {k : Loader} {anchor : Cpu}

structure CallbackSeparation (s anchor : Cpu) (p : ProcessView) : Prop where
  head : ∀ a, Binding.LoaderByte anchor.rip (sp anchor-8) a → WordApart (p.thread+8) a
  record : ∀ a, Binding.LoaderByte anchor.rip (sp anchor-8) a → WordApart (sp s+192) a

structure CallbackResult (s : Cpu) (p : ProcessView) (u v : Cpu) (q : Queue) : Prop where
  restored : Cleanup.Back u v
  ambient : Ambient u v
  head : v.mem.readSize .q (p.thread+8) = q.handler.toBitVec
  previous : v.mem.readSize .q (sp s+192) = q.previousHandler.toBitVec
  removed : (unlinked s p v.mem).readSize .q (p.thread+8) = q.previousHandler.toBitVec

theorem CallbackExit.result {cs : List Contract} {n : Nat} (h : CallbackExit s p u v q)
    (load : CallbackLoad watch s anchor u exports p l)
    (sep : CallbackSeparation s anchor p) (stage : Stage watch anchor exports u v l k n cs) :
    CallbackResult s p (changeBytes l.writes u) (changeBytes k.writes v) q := by
  obtain ⟨_,_,_,steps⟩ := stage.path
  have ambient := binding_ambient steps.run
  rw [edited_state,edited_state] at ambient ⊢
  have prior : (Binding.overlay k.writes v.mem).readSize .q (sp s+192) = q.previousHandler.toBitVec :=
    (Binding.overlay_away _ _ _ 8 (fun w m => sep.record _ (stage.loaded.support w m))).trans h.previous
  have link : (Binding.overlay l.writes u.mem).readSize .q u.regs.rsp = u.mem.readSize .q u.regs.rsp := by
    rw [load.stack]
    exact Binding.overlay_away _ _ _ 8 (fun w m => (load.area.data _ (.inl (load.current.support w m))).1)
  have b := h.restored
  refine ⟨⟨⟨b.bx,b.bp,b.event,b.error,b.ready,b.tick,b.df⟩,b.live,b.pc.trans link.symm,b.stack⟩,
    ambient,?_,prior,?_⟩
  · exact (Binding.overlay_away _ _ _ 8 (fun w m => sep.head _ (stage.loaded.support w m))).trans h.head
  · exact (read_write_word ..).trans prior

end Timer

end Discv5.ShellReceive.MacOS.X86_64
