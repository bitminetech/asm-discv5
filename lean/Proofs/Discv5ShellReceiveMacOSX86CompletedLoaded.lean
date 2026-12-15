import Proofs.Discv5ShellReceiveMacOSX86Deliver
import Proofs.Discv5ShellReceiveMacOSX86RestoreArrival
import Proofs.Discv5ShellReceiveMacOSX86Measured
import Proofs.Discv5ShellReceiveMacOSX86RestoreCancelExit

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


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

/-- The same native response determines the reference event, ownership,
ABI and loader-aware execution. If the last restoration instead cancels
the thread, only the prefix through export entry is taken. -/
def ResponseChecked (watch : Val → Prop) (r : Response i c) (l : Loader) :=
  ∃ tr v event, r.run tr v ∧ r.finish = .returned event ∧ Final i c tr v event ∧
    r.resources ∧ ReturnABI i.s v ∧
    Measured i.s i.exports i.api c tr v 228 ∧ Delivered watch r l tr event ∧
    (∀ due, waitPlan i.s c = .timer due → i.old = .enabled →
      RestoreArrival watch r l tr ∧ r.cancellation)

theorem completed_loaded (g : Loans i) (load : LoadGrants watch i l)
    (outside : ExternalPC i.s.rip (continuation i.s))
    (r : Response i c) (heap : r.space watch) : ResponseChecked watch r l := by
  obtain ⟨tr,v,event,path,finish,final,res,abi,measured⟩ :=
    completed_replay g load.layout outside r
  obtain ⟨_,run,_⟩ := measured.2
  obtain ⟨actual,reply,done⟩ := deliver g load run (by rw [abi.pc];exact outside) r heap
  rw [finish] at reply
  cases reply
  exact ⟨tr,v,event,path,finish,final,res,abi,measured,done,
    fun _ mode enabled => ⟨done.restore load mode,restore_resources mode enabled r res⟩⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
