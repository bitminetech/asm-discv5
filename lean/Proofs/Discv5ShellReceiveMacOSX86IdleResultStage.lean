import Proofs.Discv5ShellReceiveMacOSX86PairIdleStage
import Proofs.Discv5ShellReceiveMacOSX86PollPhysical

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


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive (ReceiveRequest Event)
variable {old : CancelState} {q : Queue} {process : ProcessView} {rights : Clock.Rights}
    {req : ReceiveRequest} {origin due : Nat} {poll : PairPollResult due origin} {event : Event}


theorem returned_edits (h : Restored s v) (edits : ByteEdits) :
    Restored s (changeBytes edits v) := by
  refine ByteEdits.preserve (P := Restored s) h ?_
  intro u prev _ _
  exact ⟨prev.pc,prev.sp,prev.status,prev.active,prev.saved⟩

theorem idle_code_edits {code : UInt64} (img : EventImage s v (.idle code))
    (loaded : LoadedAt s v exports l) (output : IdleArea watch s) :
    EventImage s (changeBytes l.writes v) (.idle code) := by
  have kept (ptr : Val) (free : ∀ a, HeaderApart s.regs.rdx a → WordApart ptr a) :
      (changeBytes l.writes v).mem.readSize .q ptr = v.mem.readSize .q ptr := by
    rw [Binding.edited_memory]
    exact Binding.overlay_away _ _ _ 8 (fun w m => free _ (output.output _ (.inl (loaded.support w m))))
  have size := kept _ (fun _ h => h.size)
  have kind := kept _ (fun _ h => h.kind)
  have code := kept _ (fun _ h => h.error)
  exact ⟨size.trans img.1,kind.trans img.2.1,code.trans img.2.2⟩

theorem idle_edits (result : IdleResult poll event) (img : EventImage s v event)
    (loaded : LoadedAt s v exports l) (output : IdleArea watch s) :
    EventImage s (changeBytes l.writes v) event := by
  cases result <;> exact idle_code_edits img loaded output

end Timer

end Discv5.ShellReceive.MacOS.X86_64
