import Proofs.Discv5ShellReceiveMacOSArm64ReplayPeer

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

open Discv5.ShellNow.ARM64.System (sitePC)

variable {base a : Address} {exports : String → Address} {s t : State} {xs : List Observation}

theorem Perform.access {act : Action} (h : Perform base exports s act xs t)
    (away : act.apart base a) : ∀ o ∈ xs, Independent a o := by
  cases h with
  | native => simp
  | endpoint pc entry link done =>
    rw [← pc,← link] at done
    let child := _root_.ARM64.MacOS.discv5_shell_endpoint.equal
    intro o m
    have granted := (child.memorySafety _ _ _ entry done).1 o m
    have code : Apart a s.pc 136 := by rw [pc];exact away.1
    exact ⟨subspan_apart code granted.1,
      fun p n loc => subspan_apart away.2.1 (granted.2.2.1 p n loc).1,
      fun p n loc => subspan_apart away.2.2 (granted.2.2.2 p n loc).1⟩

end Discv5.ShellReceive.MacOS.ARM64
