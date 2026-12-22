import ImportedProofs.Secp256k1Sign.StepTimerRunARM64
import Equal.Discv5WakeupARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

structure WakeLoan (P : Word → Prop) (s : State) : Prop where
  stack : ∀ q, P q → ¬ (Wakeup.ARM64.stack s).Contains q
  nested : ∀ q, P q → ¬ (Wakeup.ARM64.nestedStack s).Contains q
  written : ∀ r, Wakeup.ARM64.expected s = some r → ∀ q, P q →
    ¬ Action.ARM64.WrittenByAppend (Wakeup.ARM64.actionBoundary s) q

theorem WakeLoan.keep (g : WakeLoan P s) (result : Wakeup.ARM64.Result s t) :
    Stable P s t := by
  intro q hq
  unfold Wakeup.ARM64.Result at result
  cases eq : Wakeup.ARM64.expected s with
  | none =>
    rw [eq] at result
    unfold Memory.read8
    rw [result q (g.stack q hq) (g.nested q hq)]
  | some r =>
    rw [eq] at result
    have written := g.written r eq q hq
    unfold Memory.read8
    rw [result.2.2.2 q (g.stack q hq) (g.nested q hq) written]

end Discv5.Step.ARM64
