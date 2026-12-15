import Proofs.Discv5ShellReceiveMacOSArm64HeapReleaseStage
import Proofs.Discv5ShellReceiveMacOSArm64SocketReleaseStage
import Proofs.Discv5ShellReceiveMacOSArm64SelectedReady

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Cleanup (FreeClose FreeABI Scratch CloseResult closeWrites)


open Now (stackBase)
variable {table : DescriptorTable} {f : Fallback samples due q}
    {completion : SelectCompletion due samples.origin} {out : SelectOutput completion} {tr : Trace}

open Discv5.ShellReceive (received)


variable {l : Loader}

theorem heap_ready_stage (e : SelectLoans s api exports process req table q p)
    (run : ThroughSelect s api exports process req p f completion out tr t)
    (h : Active (context s exports process) t) (pc : t.pc = sitePC s.pc 147)
    (space : HeapSpace (context s exports process) t.mem f.old q p)
    (ready : t.readReg32 (.gpr 22) = 1)
    (current : LoadedAt (context s exports process) t l) (area : LoadArea watch (context s exports process))
    (handler : HandlerArea watch (context s exports process)) (room : NestedArea (context s exports process))
    (write : NestedWrite (context s exports process) t.mem) :
    ∃ path z, HeapToDatagram (context s exports process) t f.old q p f.free f.abi.release path z ∧
      path.length = 33 ∧ SavedFrame t z ∧
      ReadyFrameFor s z exports process (heapWrites s process p (readFD req) (timerFD q)) ∧
      Stage watch (context s exports process) t z l (l.heapReleased (context s exports process)) 65
        (heapReleaseChecks (context s exports process) f.old q p f.free f.abi.release) := by
  obtain ⟨front,v,body,k,act,site,saved,args,count,_,change,first⟩ :=
    heap_release_stage e.entry.area h pc space f.free f.abi.release current area handler room write
  have low : v.readReg .W32 (.gpr 22) ≠ 0 := by
    change ((v.readReg64 (.gpr 22)).truncate 32).zeroExtend 64 ≠ _
    rw [count,show (t.readReg64 (.gpr 22)).truncate 32 = 1 from ready];decide
  have jump := branch act site
  dsimp only at jump
  rw [if_neg low] at jump
  let z := v.setPC (sitePC s.pc 180)
  have g : Frame v z := ⟨rfl,Kept.of_regs rfl,rfl⟩
  have a := act.keep g act.live
  have last := Stage.silent jump first.loaded area g.memory (n := 1) rfl (by
    intro o m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,rfl⟩)
  have effects := run.released e space (u := v) change
  obtain ⟨_,_,_,_,_,_,before,after⟩ := run
  refine ⟨_,z,⟨front,v,rfl,body,jump⟩,by simp [k],saved_trans saved g.saved,
    ⟨effects,a.stack,args.socket.trans (after.kept.socket.trans before.socket),a.event,?_,a.live,rfl,a.aligned⟩,first.append last⟩
  rw [a.stack,a.event]; exact a.loans

end Timer

end Discv5.ShellReceive.MacOS.ARM64
