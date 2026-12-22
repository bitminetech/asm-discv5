import ImportedProofs.Secp256k1Sign.StepShortRAMARM64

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

namespace Example


theorem entry (secret : Bool) : Begin .linuxNode 2097152 (cpu secret) := by
  refine ⟨rfl,rfl,(loaded secret),⟨by cases secret <;> rfl,by change ((917504 : Word)-96) &&& 15 = 0; decide,?_⟩,?_⟩
  · cases secret <;> decide +kernel
  · cases secret <;> decide +kernel

theorem exit (secret : Bool) : ExitAccess (cpu secret) (testedScratch (cpu secret)) := by
  exact ⟨by cases secret <;> decide +kernel,by cases secret <;> decide +kernel⟩

theorem size (secret : Bool) : scratchBytes (cpu secret) = (input secret).scratch := by cases secret <;> decide +kernel

end Example

end Discv5.Step.ARM64
