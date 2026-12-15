import Proofs.Discv5ShellReceiveMacOSArm64CallbackResult
import Proofs.Discv5ShellReceiveMacOSArm64PhysicalPeer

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

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


def CallbackFacts (base stop binder : Address) (exports : String → Address) (s : State)
    (xs : List Observation) (schedule : List Binding.Event) (t : State) :=
  Binding.Run base stop binder exports s xs schedule t ∧
    (∀ ys u, Binding.Run base stop binder exports s ys schedule u → ExternalPC base u.pc →
      xs = ys ∧ t = u) ∧
    (∀ ys used u, Binding.Run base stop binder exports s ys used u →
      (∃ rest, schedule = used ++ rest) → ys.length ≤ xs.length ∧
      ∃ suffix remaining, xs = ys ++ suffix ∧ schedule = used ++ remaining ∧
        Binding.Run base stop binder exports u suffix remaining t) ∧
    (∀ a, (∀ o ∈ xs, Independent a o) → (∀ e ∈ schedule, Binding.EventFree base a e) →
      ∀ b : BitVec 8, Binding.Run base stop binder exports (patch s a b) xs
        (schedule.map (Binding.changeEvent a b)) (patch t a b) ∧
      ∀ n, ∃ v, Binding.PartialRun base stop binder exports s (xs.take n) v ∧
        Binding.PartialRun base stop binder exports (patch s a b) (xs.take n) (patch v a b))

theorem callback_facts {base stop binder : Address} {exports : String → Address} {xs : List Observation}
    {schedule : List Binding.Event}
    (run : Binding.Run base stop binder exports s xs schedule t)
    (layout : ExportLayout base exports) (loader : ExternalPC base binder)
    (last : ExternalPC base t.pc) : CallbackFacts base stop binder exports s xs schedule t := by
  have rules := Binding.rules (stop := stop) loader layout
  refine ⟨run,fun _ _ path endPC => Series.unique rules run path last.outside endPC.outside,?_,
    fun _ clear away => Binding.Run.peer run clear away⟩
  intro ys used u path fits
  obtain ⟨suffix,remaining,trace,inputs,rest⟩ := Series.bounded rules path run last.outside fits
  exact ⟨by rw [trace,List.length_append];omega,suffix,remaining,trace,inputs,rest⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
