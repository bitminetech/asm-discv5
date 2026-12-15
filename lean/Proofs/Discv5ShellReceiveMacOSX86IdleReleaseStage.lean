import Proofs.Discv5ShellReceiveMacOSX86IdleStage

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

theorem release_idle_stage (e : Entry s exports process api rights req) (t : CleanupTargets s)
    (h : At s exports u 598) (held : Held s process old q 0 u.mem) (abi : ReleaseABI)
    (empty : u.regs.r14 = 0) (code : UInt32) (value : u.regs.r13 = code.toBitVec.zeroExtend 64)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (handler : HandlerArea watch s process) (output : IdleArea watch s) :
    ∃ tr v, ReleaseIdle s u exports process old q abi tr v ∧ tr.length = 34 ∧
      Restored s v ∧ EventImage s v (nativeIdle code) ∧
      Stage watch s exports u v l (l.released s exports) 49 (releaseChecks s process old q abi) := by
  obtain ⟨front,w,run,k,point,d,err,ready,first⟩ :=
    release_stage e.layout t h held abi current area handler
  have mapped : w.regs.r13 = (UInt64.ofNat code.toNat).toBitVec := by
    rw [err,value]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  obtain ⟨tail,v,j,last,back,event,lastStage⟩ := finish_idle_stage point e.start.setup.receive e.socket
    (by rw [pairSocketReady,ready,empty];rfl) _ mapped first.loaded area output
  exact ⟨_,v,⟨front,tail,w,rfl,run,d.head,last⟩,by simp [k,j],back,event,first.append lastStage⟩

variable {errno : UInt32}

theorem lookup_idle_stage (e : Entry s exports process api rights req) (t : CleanupTargets s)
    (held : Held s process old q 0 u.mem) (clear : u.regs.r14 = 0) (site : At s exports u 590)
    (read : u.mem.readSize .d process.errnoAddress = errno.toBitVec.zeroExtend 64)
    (lookupABI : NativeVolatile) (abi : ReleaseABI)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (handler : HandlerArea watch s process) (output : IdleArea watch s) :
    ∃ tr v, IdleExit s u exports process old q lookupABI abi tr v ∧ tr.length ≤ 37 ∧
      Restored s v ∧ EventImage s v (nativeIdle errno) ∧
      Stage watch s exports u v l ((l.advance s exports Site.timerErrno.image).released s exports) 57
        (lookupCheck s process 590 lookupABI :: releaseChecks s process old q abi) := by
  obtain ⟨front,w,call,k,point,mem,value,ready,first⟩ :=
    lookup_stage site e.layout e.start.setup.receive Site.timerErrno 114 (by decide +kernel)
      (by decide +kernel) errno read lookupABI current area
  have keep : Held s process old q 0 w.mem := by
    rw [mem]; exact held.keep ((QueueFrame.refl _ _ _).push e.layout 590)
  obtain ⟨tail,v,last,n,back,event,lastStage⟩ :=
    release_idle_stage e t point keep abi (ready.trans clear) errno value first.loaded area handler output
  exact ⟨_,v,.syscall call last,by simp [k,n],back,event,first.append lastStage⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
