import ImportedProofs.Discv5HandleMessage.RISCV64Service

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


structure Policy (τ : Type) where
  common : Prop
  aligned : τ → τ → Prop
  released : τ → τ → Machine → Machine → Prop
  timed : τ → τ → Prop

def Policy.Checked {τ : Type} (policy : Policy τ) (left right : Service τ) :=
  left.entry → right.entry → policy.common →
    ∀ e f v w, left.run e v → right.run f w →
      policy.aligned e f ∧ policy.released e f v w ∧ policy.timed e f

end Discv5.HandleMessage.RISCV64
