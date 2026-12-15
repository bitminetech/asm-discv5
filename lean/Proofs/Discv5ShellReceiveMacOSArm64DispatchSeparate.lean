import Proofs.Discv5ShellReceiveMacOSArm64PhysicalCut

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

variable {s t : State} {api : Address} {exports : String → Address}
    {tr : Trace} {actions : List Action} {process : ProcessView} {samples : ClockSamples}

structure DispatchApart (s : State) (a : Address) : Prop extends BeforeWait s a where
  slot : Binding.FirstApart (s.pc-Linked.base) (savedBase s) timebaseImport a

theorem Execution.first_separate (h : Execution s exports api samples tr actions t)
    (e : WaitLoans s api exports process) {a : Address} (away : DispatchApart s a) (pending : Bool) :
    PhysicalSeparate s tr (firstPath s pending)
      (Binding.events timebaseImport (savedBase s-16) pending) a := by
  refine ⟨h.entry_apart e away.code away.frame,away.clock,?_,?_⟩
  · intro o m
    rcases List.mem_append.mp m with front | stub
    · exact away.toBeforeWait.guard o front
    cases pending with
    | true => exact away.slot.safe o stub
    | false => exact away.slot.toStubApart.safe o stub
  intro ev m
  cases pending with
  | false => contradiction
  | true =>
    rw [Binding.events,if_pos rfl,List.mem_singleton] at m
    rw [m]
    exact ⟨away.slot.slot,fun j hj => away.slot.parcel j (by omega),
      away.slot.parcel.subspan 8 8 (by decide)⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
