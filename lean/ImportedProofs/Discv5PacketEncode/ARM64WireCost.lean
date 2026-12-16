import ImportedProofs.Discv5PacketEncode.ARM64Contract
import ImportedProofs.Discv5PacketEncode.ARM64SupplyCost

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)


/-- The two dispatch instructions follow the four CTR and five GCM
    argument moves. The child events start at the callee entry PC. -/
theorem dispatch_steps (s : State) :
    (ctrTrace s).length + 1 = 5 ∧
    (gcmTrace s).length + 1 = 6 := ⟨rfl,rfl⟩

def PublicationTrace.steps (tr : PublicationTrace) : Nat :=
  5 + tr.mask.length + tr.iv.steps + tr.header.steps + tr.branch.length +
    match tr.body with
    | none => 0
    | some (events,block) => 6 + events.length + block.steps

variable {peer : Peer (packetScope l f text)} {tick : Nat}

theorem PublicationRun.bound {tr} {t : State}
    (sizes : Buffers l i a)
    (run : PublicationRun base p calls l f i a text peer tick s tr t) :
    tr.steps ≤ 27020 + maskBound i a + sealBound i a := by
  obtain ⟨masked,b,c,target,mask,iv,header,fork,tail⟩ := run
  obtain ⟨_,_,_,_,maskLimit,_⟩ := mask
  have first := iv.bound sizes
  have second := header.bound sizes
  have decision := fork.steps
  unfold PublicationTrace.steps
  rcases tail with ⟨who,none,_⟩ | ⟨other,events,block,final,someBody,gcmRun,last⟩
  · rw [none]
    rw [if_pos who] at decision
    dsimp only
    omega
  · obtain ⟨_,_,_,_,sealLimit,_⟩ := gcmRun
    have third := last.bound sizes
    rw [someBody]
    rw [if_neg other] at decision
    dsimp only
    omega

end Discv5.PacketEncode.ARM64
