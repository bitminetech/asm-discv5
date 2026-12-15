import Proofs.Discv5ShellReceiveMacOSX86HeapReleaseStage
import Proofs.Discv5ShellReceiveMacOSX86IdleReleaseStage
import Proofs.Discv5ShellReceiveMacOSX86HeapRelease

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

theorem heap_idle_stage (e : Entry s exports process api rights req) (t : CleanupTargets s)
    (space : FreeSpace s process) (nz : bitmap ≠ 0) (free : Cleanup.FreeABI)
    (h : At s exports u 598) (held : Held s process old q bitmap u.mem) (abi : ReleaseABI)
    (empty : u.regs.r14 = 0) (code : UInt32) (value : u.regs.r13 = code.toBitVec.zeroExtend 64)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (handler : HandlerArea watch s process) (room : NestedArea s) (output : IdleArea watch s) :
    ∃ tr v, HeapIdle s u exports process old q bitmap free abi tr v ∧ tr.length = 39 ∧
      Restored s v ∧ EventImage s v (nativeIdle code) ∧
      Stage watch s exports u v l (l.heapReleased s exports) 59 (heapReleaseChecks s process old q bitmap free abi) := by
  obtain ⟨front,w,run,k,point,d,err,ready,first⟩ :=
    heap_release_stage e.layout t space nz free h held abi current area handler room
  have mapped : w.regs.r13 = (UInt64.ofNat code.toNat).toBitVec := by
    rw [err,value]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  obtain ⟨tail,v,j,last,back,event,lastStage⟩ := finish_idle_stage point e.start.setup.receive e.socket
    (by rw [pairSocketReady,ready,empty];rfl) _ mapped first.loaded area output
  exact ⟨_,v,⟨front,tail,w,rfl,run,d.head,last⟩,by simp [k,j],back,event,first.append lastStage⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
