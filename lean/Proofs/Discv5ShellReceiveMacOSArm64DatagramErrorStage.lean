import Proofs.Discv5ShellReceiveMacOSArm64ReceiveStage
import Proofs.Discv5ShellReceiveMacOSArm64IdleStage
import Proofs.Discv5ShellReceiveMacOSArm64LookupStage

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


def datagramErrorSite : ErrnoSite 209 :=
  ⟨errnoImport,List.getElem_mem (by decide : 19 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length];decide⟩

theorem errno_exit_stage (h : Active c s) (pc : s.pc = sitePC c.base 210)
    (ptr : s.readReg64 .x0 = c.process.errnoAddress)
    (current : LoadedAt c s l) (area : LoadArea watch c) (output : IdleArea watch c) :
    Stage watch c s (exitErrno s) l l (2+11) ([]++[]) := by
  have first := h.step pc loadErrno (by decide) (by decide +kernel)
  rw [load_errno_execution _ _ (by rw [ptr];exact h.loans.readable)] at first
  have act : Active c (readErrno s) := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nextPC : (readErrno s).pc = sitePC c.base (211) := advance pc
  have second := act.step nextPC moveErrno (by decide) (by decide +kernel)
  rw [move_errno_execution] at second
  have frame : Frame s (errorOutput s) := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  have tail := idle_return_stage (h.keep frame h.live) (advance nextPC) (current.same frame.memory) area output
  refine Stage.append ?_ tail
  · apply Stage.segment (first.append second) current (current.same frame.memory) area
    intro addr allowed o m
    simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · have apart := (area.data _ allowed).2
      rw [← ptr] at apart
      apply DataApart.load
      simpa [evalAddrMode,MemWidth.bytes] using apart
    · exact DataApart.quiet


theorem error_to_return_stage (h : Active c s) (pc : s.pc = sitePC c.base 209)
    (current : LoadedAt c s l) (area : LoadArea watch c) (output : IdleArea watch c) (abi : ABICompletion) :
    Stage watch c s (returnedError c.base c.exports s abi c.process) l (l.advance c errnoImport)
      25 [lookupCheck c 209 abi] := by
  obtain ⟨_,v,_,call,post⟩ := invoke datagramErrorSite h pc (.common .errno) rfl abi (errnoPointer c s)
  have first := (call.lookup_visit h current area).stage
  have last := errno_exit_stage (h.unchanged post rfl).1 post.pc post.value first.loaded area output
  have all := first.append last
  rw [call.finish] at all
  exact all

end Timer

end Discv5.ShellReceive.MacOS.ARM64
