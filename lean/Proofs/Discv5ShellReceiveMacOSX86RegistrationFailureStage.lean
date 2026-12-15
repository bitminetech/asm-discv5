import Proofs.Discv5ShellReceiveMacOSX86ErrorExitStage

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

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Fresh reserve)
variable {req : ReceiveRequest} {rights : Clock.Rights} {due : Nat} {table : DescriptorTable}
    {q : Queue} {r : QueueOutput} {reg : Registration c.value.toNat due}
    {poll : PairPollResult due c.value.toNat}

variable {tr : Trace}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
variable {errno : UInt32}

def Loader.registrationFailed (l : Loader) (s : Cpu) (exports : String → Val)
    {origin due : Nat} (reg : Registration origin due) :=
  ((l.setup s exports).advance s exports Site.arm.image).afterFailure s exports reg

def registrationFailureChecks (s : Cpu) (p : ProcessView) (old : CancelState) (q : Queue)
    (abi : RegisterABI) (r : QueueOutput) {origin due : Nat} {reg : Registration origin due}
    (result : RegisterOutput reg) :=
  (setupChecks s p old abi.timer.setup r ++ [registerCheck s p q result abi.timer.register]) ++
    failureChecks s p old q reg abi.lookup abi.release

theorem registration_failure_stage (e : Entry s exports p api rights req) (t : Targets s)
    (back : CleanupTargets s) (d : Decision s exports c u) (mode : waitPlan s c = .timer due)
    (old : CancelState) (abi : RegisterABI) (opened : r.opened q) (loc : Location s p q)
    (result : RegisterOutput reg) (failed : Failure reg errno) (current : LoadedAt s u exports l)
    (area : LoadArea watch s p) (handler : HandlerArea watch s p) (output : IdleArea watch s) :
    ∃ z, Restored s z ∧ EventImage s z (nativeIdle errno) ∧
      Stage watch s exports u z l (l.registrationFailed s exports reg) 131
        (registrationFailureChecks s p old q abi r result) := by
  obtain ⟨_,_,_,w,_,_,_,ready,_,held,first⟩ :=
    setup_stage e.layout d mode e.failed old abi.timer.setup opened loc current area handler
  obtain ⟨_,_,_,x,_,_,_,kept,zero,dest,_,second⟩ :=
    registration_stage e.layout t ready held result abi.timer.register first.loaded area
  obtain ⟨_,z,_,_,restored,img,last⟩ :=
    error_exit_stage e back kept zero failed dest abi.lookup abi.release second.loaded area handler output
  exact ⟨z,restored,img,(first.append second).append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
