import ImportedProofs.Discv5PacketEncode.RISCV64Supply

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


variable {t u v : Machine} {j : Supply} {e d : BlockTrace}

theorem SupplyBlock.bound (sizes : Buffers l i a)
    (run : SupplyBlock linked p base stop l f i a j s e t) : e.steps ≤ 9000 := by
  rw [run.steps]
  have limit (kind : Segment) : (kind.count i a).toNat ≤ 1280 := by
    rw [(Segment.counts sizes).2.2 kind]
    have first := sizes.clearLen
    have second := sizes.equalLen
    have third := sizes.wireLen
    have total := sizes.wireBound
    cases kind <;> simp only [Segment.data] <;> omega
  have plain := limit .plain
  have masked := limit .masked
  have body := limit .sealedBody
  cases j with
  | iv => change (121 : Nat) ≤ 9000; decide
  | _ => simp only [Supply.count,supplyKey,copyKey,ChildKey.steps]; omega

theorem SupplyBlock.paired {i' : Input} {a' : Authdata}
    (copy : Equal Copy.RISCV64.requirements) (store : Equal StoreBE.RISCV64.requirements)
    (sizes : Buffers l i a) (other : Buffers l i' a')
    (header : (clear i a).size = (clear i' a').size)
    (wire : (resultBytes i a).size = (resultBytes i' a').size)
    (left : SupplyBlock linked p base stop l f i a j s e t)
    (right : SupplyBlock linked p base stop l f i' a' j u d v) :
    e.steps = d.steps ∧ e.children = d.children := by
  have key : supplyKey linked base l f i a j = supplyKey linked base l f i' a' j := by
    have body : (payload i a).size = (payload i' a').size := by
      rw [sizes.wireLen,other.wireLen,header] at wire
      exact Nat.add_left_cancel wire
    cases j with
    | iv => rfl
    | plain => simp only [supplyKey,Segment.dst,(Segment.counts sizes).1,
        (Segment.counts other).1,header]
    | masked => simp only [supplyKey,Segment.dst,(Segment.counts sizes).2.1,
        (Segment.counts other).2.1,header]
    | sealedBody => simp only [supplyKey,Segment.dst,Segment.count,Segment.data,header,body]
  exact ⟨by rw [left.steps,right.steps,key],
    BlockReplay.public_child copy store left.replay right.replay
      (left.key.trans (key.trans right.key.symm))⟩

end Discv5.PacketEncode.RISCV64
