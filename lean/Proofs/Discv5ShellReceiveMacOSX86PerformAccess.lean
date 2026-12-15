import Proofs.Discv5ShellReceiveMacOSX86ReplayPeer

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

variable {a : Val}

theorem Perform.access {act : Action} (h : Perform base exports s act xs t)
    (away : act.apart base a) : ∀ o ∈ xs, Independent a o := by
  cases h with
  | native => simp
  | endpoint pc entry link done =>
    rw [← pc,← link] at done
    let child := _root_.X86_64.MacOS.discv5_shell_endpoint.equal
    intro o m
    have granted := (child.memorySafety _ _ _ _ entry done).1 o m
    have code : ¬ (Discv5.ShellEndpoint.X86_64.code .macos s).Contains a := by
      unfold Discv5.ShellEndpoint.X86_64.code
      rw [pc];exact away.1
    refine ⟨?_,?_,?_⟩
    · intro j hj hit
      exact code (hit ▸ (granted.1 j hj).1)
    · intro p n loc j hj hit
      have own := (granted.2.1 p n loc j hj).1
      rw [← hit] at own
      exact own.elim away.2.1 away.2.2.2
    · intro p n loc j hj hit
      have own := (granted.2.2 p n loc j hj).1
      rw [← hit] at own
      exact away.2.2.1 own

end Discv5.ShellReceive.MacOS.X86_64
