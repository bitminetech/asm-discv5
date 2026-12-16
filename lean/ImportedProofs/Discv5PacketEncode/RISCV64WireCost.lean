import ImportedProofs.Discv5PacketEncode.RISCV64Contract
import ImportedProofs.Discv5PacketEncode.RISCV64SupplyCost

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

open Discv5.PacketSeal.RISCV64 (maskBound sealBound)


/-- The two dispatch instructions follow the four CTR and five GCM
    argument moves. The child events start at the callee entry PC. -/
theorem dispatch_steps (linked : LinkedImage) (base : Address) (l : Layout)
    (f : Discv5.PacketEncode.Frame) (s : Machine) :
    (ctrTrace linked s base l.dest l.head f.workingSP).length + 1 = 5 ∧
    (gcmTrace linked s base l.key l.head l.message.base).length + 1 = 6 := ⟨rfl,rfl⟩

def PublicationTrace.steps (tr : PublicationTrace) : Nat :=
  5 + tr.mask.length + tr.iv.steps + tr.header.steps + tr.branch.length +
    match tr.body with
    | none => 0
    | some (events,block) => 6 + events.length + block.steps

variable {peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick : Nat}

theorem PublicationRun.bound {tr} {t : Machine}
    (sizes : Buffers l i a)
    (run : PublicationRun linked p base stop l f i a text peer tick s tr t) :
    tr.steps ≤ 27020 + maskBound + sealBound i a := by
  obtain ⟨masked,b,c,target,mask,iv,header,fork,tail⟩ := run
  obtain ⟨_,_,_,_,_,_,maskLimit,_⟩ := mask
  rw [cipherObservations,List.length_map] at maskLimit
  have first := iv.bound sizes
  have second := header.bound sizes
  have decision := fork.steps
  unfold PublicationTrace.steps
  rcases tail with ⟨who,none,_⟩ | ⟨other,events,block,final,someBody,gcmRun,last⟩
  · rw [none]
    rw [if_pos who] at decision
    dsimp only
    omega
  · obtain ⟨_,_,_,_,_,_,sealLimit,_⟩ := gcmRun
    rw [cipherObservations,List.length_map] at sealLimit
    have third := last.bound sizes
    rw [someBody]
    rw [if_neg other] at decision
    dsimp only
    omega

end Discv5.PacketEncode.RISCV64
