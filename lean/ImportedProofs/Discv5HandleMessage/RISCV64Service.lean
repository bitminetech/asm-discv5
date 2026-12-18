import ImportedProofs.Discv5HandleMessage.RISCV64Handoff

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


/-- A projection of a particular verified handler onto the dispatcher
    call site. The native trace type and its instruction cost are retained. -/
structure Service (τ : Type) where
  entry : Prop
  run : τ → Machine → Prop
  steps : τ → Nat
  bound : Prop
  result : τ → Machine → Prop
  safe : τ → Machine → Prop
  isolated : τ → Machine → Prop
  effects : τ → Machine → Prop

structure Certified {τ : Type} (p : Placement) (code : Address → Prop) (start : Machine)
    (g : Service τ) : Prop where
  terminates : g.entry → (∃ e v, g.run e v) ∧ g.bound
  check : g.entry → ∀ e v, g.run e v →
    g.result e v ∧ g.safe e v ∧ g.isolated e v ∧ g.effects e v ∧
    OnPing.RISCV64.Returned start v ∧
    ∀ q, code q → (ramView p v).read8 q = (ramView p start).read8 q

end Discv5.HandleMessage.RISCV64
