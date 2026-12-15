import Proofs.Discv5ShellReceiveMacOSX86HeapReleaseStage
import Proofs.Discv5ShellReceiveMacOSX86SocketReleaseStage
import Proofs.Discv5ShellReceiveMacOSX86SelectDatagram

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

variable {bitmap : Val}

theorem heap_socket_stage (e : Entry s exports process api rights req) (t : CleanupTargets s)
    (space : FreeSpace s process) (nz : bitmap ≠ 0) (free : Cleanup.FreeABI)
    (h : At s exports u 598) (held : Held s process old q bitmap u.mem) (abi : ReleaseABI)
    (ready : pairSocketReady u) (clear : u.regs.r13 = 0)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) (handler : HandlerArea watch s process) (room : NestedArea s) :
    ∃ tr v, HeapSocket s u exports process old q bitmap free abi tr v ∧ tr.length = 26 ∧
      At s exports v 741 ∧ v.regs.r13 = 0 ∧
      Stage watch s exports u v l (l.heapReleased s exports) 46 (heapReleaseChecks s process old q bitmap free abi) := by
  obtain ⟨front,w,run,k,point,d,err,flags,first⟩ :=
    heap_release_stage e.layout t space nz free h held abi current area handler room
  have test : pairSocketReady w = true := by rw [pairSocketReady,flags];exact ready
  obtain ⟨tail,v,j,branch,site,same,regs⟩ := after_restore point e.layout.outside e.socket
  have last := Stage.silent branch first.loaded area same j (restore_silent point branch j)
  rw [test] at site
  exact ⟨_,v,⟨front,tail,w,rfl,run,d.head,branch⟩,by simp [k,j],site,by rw [regs,err,clear],first.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
