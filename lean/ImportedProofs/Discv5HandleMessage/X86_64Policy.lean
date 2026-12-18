import ImportedProofs.Discv5HandleMessage.X86_64Service

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


structure Policy (τ : Type) where
  common : Prop
  aligned : τ → τ → Prop
  released : τ → τ → Cpu → Cpu → Prop
  timed : τ → τ → Prop

def Policy.Checked {τ : Type} (policy : Policy τ) (left right : Service τ) :=
  left.entry → right.entry → policy.common →
    ∀ e f v w, left.run e v → right.run f w →
      policy.aligned e f ∧ policy.released e f v w ∧ policy.timed e f

end Discv5.HandleMessage.X86_64
