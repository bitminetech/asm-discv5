import Proofs.Discv5ShellReceiveMacOSX86ReachPause
import Proofs.Discv5ShellReceiveMacOSX86Measured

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

def PauseChecked (watch : Val → Prop) (p : Pause i c) (l : Loader) :=
  ∃ tr v, p.path tr v ∧ Measured i.s i.exports i.api c tr v 164 ∧ p.ownership v ∧
    ClockGranted i.s i.api i.rights tr.clock ∧ v.ms = none ∧ p.cleanup v ∧
    Ambient i.s v ∧ v.flags.df = false ∧
    p.arrival watch l tr

theorem paused_loaded (g : Loans i) (load : LoadGrants watch i l)
    (p : Pause i c) (heap : p.heap watch) : PauseChecked watch p l := by
  obtain ⟨tr,v,path,measured,owner,grant,live,cleanup,ambient,df⟩ := paused_replay g load.layout p
  obtain ⟨_,run,_⟩ := measured.2
  obtain ⟨op,pc⟩ := pause_target p path
  exact ⟨tr,v,path,measured,owner,grant,live,cleanup,ambient,df,
    reach_pause g load run (by rw [pc];exact load.layout op) p heap⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
