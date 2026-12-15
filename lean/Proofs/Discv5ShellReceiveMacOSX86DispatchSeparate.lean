import Proofs.Discv5ShellReceiveMacOSX86PhysicalCut

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOS.Imports
namespace Timer

variable {tr : Trace} {p : ProcessView} {rights : Clock.Rights} {req : ReceiveRequest}

open Discv5.ShellReceive.MacOSWait (WaitPlan)

structure DispatchApart (s : Cpu) (a : Val) : Prop extends UntilSlot s a where
  slot : ∀ i ∈ intelImages, Binding.FirstApart s.rip (sp s-8) i a

theorem Execution.first_separate (h : Execution s exports api c tr actions t)
    (e : EntryLoans s exports) {a : Val} (away : DispatchApart s a) (pending : Bool) :
    let mode := waitPlan s c
    PhysicalSeparate s tr (firstPath s mode pending)
      (Binding.events (firstImage mode) (sp s-8-16) pending) a := by
  let mode := waitPlan s c
  have ready := away.slot _ (first_site mode).2.1
  refine ⟨h.entry_apart e away.code away.saves away.link,away.clock,?_,?_⟩
  · intro o m
    rcases List.mem_append.mp m with front | stub
    · exact first_safe away.toUntilSlot mode o front
    cases pending with
    | true => exact ready.safe o stub
    | false =>
      change o ∈ [Binding.trampolineTrace s.rip (firstImage mode)] at stub
      rw [List.mem_singleton] at stub
      rw [stub]
      exact ready.toStubApart.safe
  intro ev m
  cases pending with
  | false => contradiction
  | true =>
    rw [Binding.events,if_pos rfl,List.mem_singleton] at m
    rw [m]
    have pos : sp s - 8 - 16 + 8 = sp s - 8 - 8 := by
      rw [BitVec.sub_eq_add_neg (sp s-8) 16,BitVec.add_assoc,BitVec.sub_eq_add_neg (sp s-8) 8]
      exact congrArg (fun v => sp s-8+v) (by decide +kernel : -16#64 + 8 = -8)
    exact ⟨ready.slot,ready.cookie,by rw [pos]; exact ready.index⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
