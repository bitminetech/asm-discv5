import ImportedProofs.Discv5HandleMessage.X86_64Handoff

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


/-- A projection of a particular verified handler onto the dispatcher
    call site. The native trace type and its instruction cost are retained. -/
structure Service (τ : Type) where
  entry : Prop
  run : τ → Cpu → Prop
  steps : τ → Nat
  bound : Prop
  result : τ → Cpu → Prop
  safe : τ → Cpu → Prop
  isolated : τ → Cpu → Prop
  effects : τ → Cpu → Prop

structure Certified {τ : Type} (code : Address → Prop) (start : Cpu)
    (g : Service τ) : Prop where
  terminates : g.entry → (∃ e v, g.run e v) ∧ g.bound
  check : g.entry → ∀ e v, g.run e v →
    g.result e v ∧ g.safe e v ∧ g.isolated e v ∧ g.effects e v ∧
    OnPing.X86_64.Returned start v ∧
    ∀ q, code q → (byteView v.mem).read8 q = (byteView start.mem).read8 q

end Discv5.HandleMessage.X86_64
