import Proofs.Discv5ShellReceiveMacOSArm64Replay
import Proofs.Discv5ShellReceiveMacOSArm64EndpointFrame
import Proofs.Discv5ShellReceiveMacOSArm64LinkedPeer

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation)
open Discv5.ShellEndpoint.ARM64 (input output continuation)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {s t : State} {base stop a : Address} {exports : String → Address}
    {tr : List Observation} {act : Action} {actions : List Action}

def Action.patchAt (a : Address) (b : BitVec 8) : Action → Action
  | .native op arg sp link abi r =>
    .native op arg sp link abi {r with memory := r.memory.write8 a b}
  | .endpoint sender event sp => .endpoint sender event sp

def Action.apart (base a : Address) : Action → Prop
  | .native .. => True
  | .endpoint sender event _ =>
    Apart a (LocalCall.target base .endpoint) 136 ∧ Apart a sender 24 ∧ Apart a event 32

theorem Perform.commute (h : Perform base exports s act tr t) (b : BitVec 8)
    (safe : act.apart base a) :
    Perform base exports (patch s a b) (act.patchAt a b) tr (patch t a b) := by
  cases h with
  | @native op abi r pc =>
    exact .native (s := patch s a b) (op := op) (abi := abi)
      (result := {r with memory := r.memory.write8 a b}) pc
  | endpoint pc entry link done =>
    have away : Endpoint.Elsewhere s a := ⟨by rw [pc]; exact safe.1,safe.2.1,safe.2.2⟩
    refine .endpoint (s := patch s a b) pc (away.entry entry b) link ?_
    rw [← pc,← link] at done ⊢
    exact away.commute entry b done

theorem Replay.commute (run : Replay base stop exports s tr actions t) (b : BitVec 8)
    (separate : ∀ o ∈ tr, Independent a o) (access : ∀ e ∈ actions, e.apart base a) :
    Replay base stop exports (patch s a b) tr (actions.map (Action.patchAt a b)) (patch t a b) := by
  induction run with
  | finish path => exact .finish (LinkedRun.commute path b separate)
  | boundary front effect _ ih =>
    refine .boundary (LinkedRun.commute front b ?_) (effect.commute b (access _ (by simp)))
      (ih ?_ ?_)
    · exact fun _ h => separate _ (List.mem_append_left _ (List.mem_append_left _ h))
    · exact fun _ h => separate _ (List.mem_append_right _ h)
    · exact fun _ h => access _ (List.mem_cons_of_mem _ h)

end Discv5.ShellReceive.MacOS.ARM64
