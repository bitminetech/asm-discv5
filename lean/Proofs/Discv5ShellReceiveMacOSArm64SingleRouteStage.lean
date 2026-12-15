import Proofs.Discv5ShellReceiveMacOSArm64SingleVisit
import Proofs.Discv5ShellReceiveMacOSArm64SenderExitLoans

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

theorem single_route_stage (h : Active c s) (pc : s.pc = sitePC c.base 176)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    let result := s.readReg .W32 .x0
    let dest := if result.getLsbD 31 then 209 else if result = 0 then 178 else 180
    Stage watch c s (s.setPC (sitePC c.base dest)) l l 2 [] := by
  let v := changeBytes l.writes s
  obtain ⟨pos,_,live,_⟩ := exit_fields s l.writes
  obtain ⟨xs,n,quiet,run⟩ := poll_test (s := v) (current.exit_image area h.loans.idle.image)
    (live.trans h.live) h.loans.idle.outside (pos.trans pc)
  have word : v.readReg .W32 .x0 = s.readReg .W32 .x0 := by
    refine ByteEdits.preserve (P := fun u : State => u.readReg .W32 .x0 = s.readReg .W32 .x0) rfl ?_
    exact fun _ prev _ _ => prev
  have set (p : Address) : v.setPC p = changeBytes l.writes (s.setPC p) := by
    refine ByteEdits.both (P := fun a b : State => a.setPC p = b) rfl ?_
    intro a b eq w _
    rw [patch_setPC,eq]
  rw [word,set] at run
  refine ⟨rfl,current.same rfl,xs,[],n,.block run.block ?_⟩
  intro o m a ha
  obtain ⟨rd,wr⟩ := quiet o m
  obtain ⟨i,pc⟩ := run.fetch_sites o m
  exact ⟨by rw [pc];exact area.guardCode _ ha i,by simp [rd],by simp [wr]⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
