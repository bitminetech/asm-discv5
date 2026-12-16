import ImportedProofs.Discv5PacketEncode.X86_64Contract
import ImportedProofs.Discv5PacketEncode.X86_64SupplyCost

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}


/-- The two dispatch instructions follow the four CTR and five GCM
    argument moves. The child events start at the callee entry PC. -/
theorem dispatch_steps (s : Cpu) :
    (ctrTrace s).length + 1 = 5 ∧
    (gcmTrace s).length + 1 = 6 := ⟨rfl,rfl⟩

def PublicationTrace.steps (tr : PublicationTrace) : Nat :=
  5 + tr.mask.length + tr.iv.steps + tr.header.steps + tr.branch.length +
    match tr.body with
    | none => 0
    | some (events,block) => 6 + events.length + block.steps

variable {peer : Peer (packetScope l f text)} {tick : Nat}

theorem PublicationRun.bound {tr} {t : Cpu}
    (sizes : Buffers l i a)
    (run : PublicationRun base p calls g auth l f i a text peer tick s tr t) :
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

end Discv5.PacketEncode.X86_64
