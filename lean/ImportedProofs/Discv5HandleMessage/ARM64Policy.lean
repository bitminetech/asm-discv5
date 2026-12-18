import ImportedProofs.Discv5HandleMessage.ARM64Service

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


structure Policy (τ : Type) where
  common : Prop
  aligned : τ → τ → Prop
  released : τ → τ → State → State → Prop
  timed : τ → τ → Prop

def Policy.Checked {τ : Type} (policy : Policy τ) (left right : Service τ) :=
  left.entry → right.entry → policy.common →
    ∀ e f v w, left.run e v → right.run f w →
      policy.aligned e f ∧ policy.released e f v w ∧ policy.timed e f

end Discv5.HandleMessage.ARM64
