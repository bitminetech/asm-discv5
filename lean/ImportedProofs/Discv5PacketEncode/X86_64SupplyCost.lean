import ImportedProofs.Discv5PacketEncode.X86_64Supply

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


variable {t u v : Cpu} {j : Supply} {e d : BlockTrace}

theorem SupplyBlock.bound (sizes : Buffers l i a)
    (run : SupplyBlock base p calls g l f i a j s e t) : e.steps ≤ 9000 := by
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
  | iv => change (27 : Nat) ≤ 9000; decide
  | _ => simp only [Supply.count,supplyKey,copyKey,ChildKey.steps]; omega

theorem SupplyBlock.paired {i' : Input} {a' : Authdata}
    (copy : Equal Copy.X86_64.requirements) (store : Equal StoreBE.X86_64.requirements)
    (sizes : Buffers l i a) (other : Buffers l i' a')
    (header : (clear i a).size = (clear i' a').size)
    (wire : (resultBytes i a).size = (resultBytes i' a').size)
    (left : SupplyBlock base p calls g l f i a j s e t)
    (right : SupplyBlock base p calls g l f i' a' j u d v) :
    e.steps = d.steps ∧ e.children = d.children := by
  have key : supplyKey base p l f i a j = supplyKey base p l f i' a' j := by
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

end Discv5.PacketEncode.X86_64
