import Proofs.Discv5ShellReceiveMacOSX86IdleReleaseStage
import Proofs.Discv5ShellReceiveMacOSX86PairIdle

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


def Loader.afterIdlePair (l : Loader) (s : Cpu) (exports : String → Val)
    (p : PairPollResult due origin) : Loader :=
  match p with
  | .error .. => (l.advance s exports Site.timerErrno.image).released s exports
  | _ => l.released s exports

def idlePairChecks (s : Cpu) (p : ProcessView) (old : CancelState) (q : Queue)
    (poll : PairPollResult due origin) (get : NativeVolatile) (abi : ReleaseABI) :=
  match poll with
  | .error .. => lookupCheck s p 590 get :: releaseChecks s p old q abi
  | _ => releaseChecks s p old q abi

theorem pair_idle_stage (e : Entry s exports process api rights req) (t : CleanupTargets s)
    (held : Held s process old q 0 u.mem) (clear : u.regs.r13 = 0)
    (result : IdleResult poll event) (dest : PairRoute s exports process u poll)
    (lookupABI : NativeVolatile) (abi : ReleaseABI)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (handler : HandlerArea watch s process) (output : IdleArea watch s) :
    ∃ tr v, IdleExit s u exports process old q lookupABI abi tr v ∧ tr.length ≤ 37 ∧
      Restored s v ∧ EventImage s v event ∧
      Stage watch s exports u v l (l.afterIdlePair s exports poll) 57
        (idlePairChecks s process old q poll lookupABI abi) := by
  cases result with
  | error err valid =>
    obtain ⟨site,empty,read⟩ := dest
    exact lookup_idle_stage e t held empty site read lookupABI abi current area handler output
  | elapsed =>
    obtain ⟨site,empty⟩ := dest
    obtain ⟨tr,v,last,n,back,image,path⟩ :=
      release_idle_stage e t site held abi empty 0 clear current area handler output
    exact ⟨tr,v,.direct last,by omega,back,image,path.widen (by decide)⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
