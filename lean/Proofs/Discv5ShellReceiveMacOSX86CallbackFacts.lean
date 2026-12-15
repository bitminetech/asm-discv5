import Proofs.Discv5ShellReceiveMacOSX86CallbackResult
import Proofs.Discv5ShellReceiveMacOSX86PhysicalPeer

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


def CallbackFacts (base stop binder : Val) (exports : String → Val) (s : Cpu)
    (xs : List Access) (schedule : List Binding.Event) (t : Cpu) :=
  Binding.Run base stop binder exports s xs schedule t ∧
    (∀ ys u, Binding.Run base stop binder exports s ys schedule u → ExternalPC base u.rip →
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

theorem callback_facts {binder : Val}
    {schedule : List Binding.Event}
    (run : Binding.Run base stop binder exports s xs schedule t)
    (layout : ExportLayout base exports) (loader : ExternalPC base binder)
    (last : ExternalPC base t.rip) : CallbackFacts base stop binder exports s xs schedule t := by
  have rules := Binding.rules (stop := stop) loader layout
  refine ⟨run,fun _ _ path endPC => Series.unique rules run path last.outside endPC.outside,?_,
    fun _ clear away => Binding.Run.peer run clear away⟩
  intro ys used u path fits
  obtain ⟨suffix,remaining,trace,inputs,rest⟩ := Series.bounded rules path run last.outside fits
  exact ⟨by rw [trace,List.length_append];omega,suffix,remaining,trace,inputs,rest⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
