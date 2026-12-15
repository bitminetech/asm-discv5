import Proofs.Discv5ShellReceiveMacOSArm64ReceivePost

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


theorem receive_sign_stage (h : Active c s) (pc : s.pc = sitePC c.base 189)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    let pos := if (s.readReg64 .x0).getLsbD 63 then 209 else 190
    let t := s.setPC (sitePC c.base pos)
    Active c t ∧ Stage watch c s t l l 1 [] := by
  have sign := receive_sign_step (s := s) h.loans.idle.image h.live
    (pc ▸ h.loans.idle.outside receiveSignSlot) pc
  have skip : s.pc + 80 = sitePC c.base 209 := by
    rw [pc]; simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have fall : s.advancePC = s.setPC (sitePC c.base 190) := by
    change s.setPC (s.pc + 4) = _
    exact congrArg s.setPC (advance pc)
  rw [skip,fall,← apply_ite (fun n => s.setPC (sitePC c.base n))] at sign
  refine ⟨h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live,Stage.silent sign current area rfl rfl ?_⟩
  intro o m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨rfl,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
