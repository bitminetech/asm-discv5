import Proofs.Discv5ShellReceiveMacOSArm64MaskStage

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


theorem unlink_stage (h : Active c s) (pc : s.pc = sitePC c.base 150) (p : PopSpace c s.mem)
    (current : LoadedAt c s l) (area : LoadArea watch c) (ha : HandlerArea watch c) :
    Stage watch c s (closeReady s) l l 4 [] := by
  have finish : LoadedAt c (closeReady s) l := by
    apply current.handler ha
    change Changes (handlerWrite c) s.mem (restoredHead s).mem
    rw [pop_mem h p]
    exact quad (Changes.refl (handlerWrite c) s.mem) (s.mem.read64 (c.sp+248))
      (p := c.process.thread+8) (fun i hi => .inr ⟨i,hi,rfl⟩)
  refine Stage.block (unlink_block h pc p) h.loans.idle.outside area current finish ?_
  intro addr m i
  have frame : Apart addr s.sp 272 := by rw [h.stack];exact (area.data _ m).1
  rcases i with ⟨n,hn⟩
  rcases quad_cases ⟨n,hn⟩ with rfl|rfl|rfl|rfl
  · exact DataApart.load (frame.subspan 256 8 (by decide))
  · exact DataApart.load (frame.subspan 248 8 (by decide))
  · have thread : Apart addr (s.mem.read64 (s.sp+256)+8) 8 := by
      rw [h.stack,p.thread];exact ha.head _ m
    exact DataApart.store thread
  · exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.ARM64
