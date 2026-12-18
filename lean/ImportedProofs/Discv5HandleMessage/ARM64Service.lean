import ImportedProofs.Discv5HandleMessage.ARM64Handoff

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


/-- A projection of a particular verified handler onto the dispatcher
    call site. The native trace type and its instruction cost are retained. -/
structure Service (τ : Type) where
  entry : Prop
  run : τ → State → Prop
  steps : τ → Nat
  bound : Prop
  result : τ → State → Prop
  safe : τ → State → Prop
  isolated : τ → State → Prop
  effects : τ → State → Prop

structure Certified {τ : Type} (code : Address → Prop) (start : State)
    (g : Service τ) : Prop where
  terminates : g.entry → (∃ e v, g.run e v) ∧ g.bound
  check : g.entry → ∀ e v, g.run e v →
    g.result e v ∧ g.safe e v ∧ g.isolated e v ∧ g.effects e v ∧
    OnPing.ARM64.Returned start v ∧
    ∀ q, code q → v.mem.read8 q = start.mem.read8 q

end Discv5.HandleMessage.ARM64
