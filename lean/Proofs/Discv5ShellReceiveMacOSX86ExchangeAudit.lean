import Proofs.Discv5ShellReceiveMacOSX86PauseBoundaries

namespace Discv5.ShellReceive.MacOS.X86_64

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

def CompleteAudit (r : Response i c) (l : Loader) :=
  ∃ tr v event, r.run tr v ∧ r.finish = .returned event ∧ Final i c tr v event ∧
    r.resources ∧ ReturnABI i.s v ∧
    Measured i.s i.exports i.api c tr v 228 ∧ ReturnedLoaded i l c tr event ∧
    Delivered r l tr event ∧
    (∀ due, waitPlan i.s c = .timer due → i.old = .enabled →
      RestoreArrival r l tr ∧ r.cancellation ∧
        Reached i l c tr .cancellationState)

def PauseAudit (p : Pause i c) (l : Loader) :=
  ∃ tr v, p.path tr v ∧ Measured i.s i.exports i.api c tr v 164 ∧ p.ownership v ∧
    ClockGranted i.s i.api i.rights tr.clock ∧ v.ms = none ∧ p.cleanup v ∧
    Ambient i.s v ∧ v.flags.df = false ∧
    p.arrival l tr ∧ p.reached l tr

theorem complete_audit (g : Loans i) (load : LoadGrants i l)
    (outside : ExternalPC i.s.rip (continuation i.s))
    (r : Response i c) (heap : r.heap) : CompleteAudit r l := by
  obtain ⟨tr,v,event,path,finish,final,res,abi,measured,done,cancel⟩ :=
    completed_loaded g load outside r heap
  refine ⟨tr,v,event,path,finish,final,res,abi,measured,
    done.returned g load outside final.bound,done,?_⟩
  intro due mode enabled
  obtain ⟨arrival,release⟩ := cancel due mode enabled
  exact ⟨arrival,release,restore_boundary g load final.bound arrival⟩

theorem pause_audit (g : Loans i) (load : LoadGrants i l)
    (p : Pause i c) (heap : p.heap) : PauseAudit p l := by
  obtain ⟨tr,v,path,measured,owner,grant,live,cleanup,ambient,df,arrive⟩ := paused_loaded g load p heap
  exact ⟨tr,v,path,measured,owner,grant,live,cleanup,ambient,df,arrive,
    pause_boundaries g load p (Nat.le_trans measured.1 (by decide)) arrive⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
