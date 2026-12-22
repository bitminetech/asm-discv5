import ImportedProofs.Secp256k1Sign.WhoEncoded
import ImportedProofs.Discv5SendMessage.Dispatch

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open PacketEncode (Bytes)
open SendMessage (Layout)

structure Outbound (m : Memory) (l : Layout) (wire : ByteArray) : Prop where
  limit : wire.size ≤ 533
  output : Crypto.HMACSHA256.EncodedByteList m l.output.base ⟨1304,24,wire⟩

theorem Outbound.readback {m : Memory} {l : Layout} {wire : ByteArray} (ok : Outbound m l wire) :
    m.read64 (l.output.base + 16) = BitVec.ofNat 64 wire.size ∧
    Bytes m (l.output.base + 24) wire.data.toList :=
  ⟨ok.output.count,Bytes.of_list (v := ⟨1304,24,wire⟩) ok.output⟩

end Discv5.OnWhoareyou
