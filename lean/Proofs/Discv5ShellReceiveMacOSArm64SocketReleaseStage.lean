import Proofs.Discv5ShellReceiveMacOSArm64IdleResultStage
import Proofs.Discv5ShellReceiveMacOSArm64PairReceiving

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellReceive (Event)
variable {old : CancelState} {q : Queue} {origin due : Nat}


variable {api : Address} {exports : String → Address} {process : ProcessView}

theorem release_ready_stage (e : TimerLoans s api exports process) (layout : HeadLayout s exports process q)
    (h : Active (context s exports process) t) (pc : t.pc = sitePC s.pc 147)
    (space : ReleaseSpace (context s exports process) t.mem old q)
    (before : TimerMemory s t process) (raw : HeadPerm s t process)
    (ready : t.readReg .W32 (.gpr 22) ≠ 0) (abi : ReleaseABI)
    (current : LoadedAt (context s exports process) t l) (area : LoadArea watch (context s exports process))
    (handler : HandlerArea watch (context s exports process)) :
    let c := context s exports process
    ∃ tr z, ToDatagram (context s exports process) t old q abi tr z ∧ tr.length = 26 ∧
      SavedFrame t z ∧ ReadyFrame s z exports process ∧
      Stage watch c t z l (l.released c) 50 (releaseChecks c old q abi) := by
  obtain ⟨front,v,path,n,act,site,saved,args,count,_,mem,head,first⟩ :=
    release_stage e.area h pc space abi current area handler
  have low : v.readReg .W32 (.gpr 22) ≠ 0 := by
    change pollWord (v.readReg64 (.gpr 22)) ≠ _
    rw [count]; exact ready
  have jump := branch act site
  dsimp only at jump
  rw [if_neg low] at jump
  let z := v.setPC (sitePC s.pc 180)
  have f : Frame v z := ⟨rfl,Kept.of_regs rfl,rfl⟩
  have a := act.keep f act.live
  have last := Stage.silent jump first.loaded area f.memory (n := 1) rfl (by
    intro o m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,rfl⟩)
  have effects := released_effect layout before raw abi.result mem head
  refine ⟨_,z,⟨front,v,rfl,path,jump⟩,by simp [n],saved_trans saved f.saved,
    ⟨effects,a.stack,args.socket.trans before.socket,a.event,?_,a.live,rfl,a.aligned⟩,first.append last⟩
  rw [a.stack,a.event]; exact a.loans

end Timer

end Discv5.ShellReceive.MacOS.ARM64
