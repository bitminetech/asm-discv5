import ImportedProofs.Secp256k1Sign.StepTimerRunX86_64
import Equal.Discv5WakeupX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

structure WakeLoan (P : Word → Prop) (s : Cpu) : Prop where
  stack : ∀ q, P q → ¬ (Wakeup.X86_64.stack s).Contains q
  nested : ∀ q, P q → ¬ (Wakeup.X86_64.nestedStack s).Contains q
  written : ∀ r, Wakeup.X86_64.expected s = some r → ∀ q, P q →
    ¬ (Discv5.Baseline.Region.mk (Action.X86_64.countField s) 8).Contains q ∧
    ¬ (Discv5.Baseline.Region.mk (Action.X86_64.output s) Wakeup.length).Contains q

theorem WakeLoan.keep (g : WakeLoan P s) (result : Wakeup.X86_64.Result s t) :
    Stable P s t := by
  intro q hq
  unfold Wakeup.X86_64.Result at result
  cases eq : Wakeup.X86_64.expected s with
  | none =>
    rw [eq] at result
    exact result.2 q (g.stack q hq) (g.nested q hq)
  | some r =>
    rw [eq] at result
    have written := g.written r eq q hq
    exact result.2.2.2.2 q (g.stack q hq) (g.nested q hq) written.1 written.2

end Discv5.Step.X86_64
