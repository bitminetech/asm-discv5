import Proofs.Discv5ShellReceiveMacOSArm64GuardTrace
import Proofs.Discv5ShellReceiveMacOSArm64ArrivalUnique

namespace Discv5.ShellReceive.MacOS.ARM64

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

structure BeforeWait (s : State) (a : Address) : Prop where
  code : ∀ i : Slot, Apart a (sitePC s.pc i.val) 4
  frame : Apart a (savedBase s) 64
  clock : Clock.Elsewhere (Now.childState s) a
  deadline : Apart a (s.readReg64 .x1) 8

theorem BeforeWait.guard {s : State} {a : Address} (h : BeforeWait s a) :
    ∀ o ∈ guardTrace s, Independent a o := by
  have pc10 : sitePC s.pc 9 + 4 = sitePC s.pc 10 := by simp [sitePC,BitVec.add_assoc]
  have pc11 : sitePC s.pc 10 + 4 = sitePC s.pc 11 := by simp [sitePC,BitVec.add_assoc]
  intro o mem
  simp only [guardTrace,pc10,pc11,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨h.code ⟨9,by decide⟩,by simp,by simp⟩
  · refine ⟨h.code ⟨10,by decide⟩,?_,by simp⟩
    intro p n eq
    cases eq
    exact h.deadline
  · exact ⟨h.code ⟨11,by decide⟩,by simp,by simp⟩
  · exact ⟨h.code ⟨12,by decide⟩,by simp,by simp⟩

theorem Execution.separate_after_guard {s t : State} {api a : Address} {exports : String → Address}
    {tr : Trace} {actions : List Action} {process : ProcessView} {samples : ClockSamples}
    (r : Execution s exports api samples tr actions t) (e : WaitLoans s api exports process)
    (pre : BeforeWait s a) {rest : List Observation} (eq : tr.body = guardTrace s ++ rest)
    (safe : ∀ o ∈ rest, Independent a o) (acts : ∀ x ∈ actions, x.apart s.pc a) :
    Separate s tr actions a := by
  refine ⟨r.entry_apart e pre.code pre.frame,pre.clock,?_,acts⟩
  rw [eq]
  intro o mem
  exact (List.mem_append.mp mem).elim (pre.guard o) (safe o)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
