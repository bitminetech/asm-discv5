import Proofs.Discv5ShellReceiveMacOSArm64SingleChoiceStage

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


open Discv5.ShellReceive.MacOSWait (WaitPlan)
variable {mode : WaitPlan}

theorem single_record_stage (h : Active c s) (pc : s.pc = sitePC c.base 169)
    (grant : RecordLoans c.base s) (current : LoadedAt c s l)
    (area : LoadArea watch c) (socket : SocketArea watch c s) :
    Stage watch c s (recordState s 6) l l 6 [] := by
  have loans : ErrorLoans c.base c.stop c.exports c.process s.sp c.event s.mem := by
    rw [h.stack];exact h.loans
  have block := single_record_block loans grant pc h.live
  have finish : LoadedAt c (recordState s 6) l := by
    apply current.frame area
    change Changes _ s.mem ((s.mem.write32 (s.sp+200) ((pollSocket s).truncate 32)).write32 (s.sp+204) 1)
    rw [h.stack]
    have frame : Changes.Allows (localWrite c) c.sp 272 := fun j hj => .inl ⟨j,hj,rfl⟩
    exact ((Changes.refl _ _).word _ (frame.part 200 4 (by decide))).word _ (frame.part 204 4 (by decide))
  refine Stage.block block loans.idle.outside area current finish ?_
  intro a m i
  have frame : Apart a s.sp 272 := by rw [h.stack];exact (area.data _ m).1
  rcases i with ⟨n,hn⟩
  rcases sixCases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl
  · have fd : Apart a (s.readReg64 (.gpr 19)+0#64) 8 := by rw [BitVec.add_zero];exact socket a m
    exact DataApart.load fd
  · exact DataApart.store (frame.subspan 200 4 (by decide))
  · exact DataApart.quiet
  · exact DataApart.store (frame.subspan 204 4 (by decide))
  all_goals exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.ARM64
