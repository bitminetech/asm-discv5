import ImportedProofs.Secp256k1Sign.WhoEncoderStack

namespace Discv5.OnWhoareyou

open EthLibIdentity.Networking.Discv5 (SessionKeys)
open PacketEncode (Output)

set_option maxRecDepth 46000
set_option maxHeartbeats 2600000

attribute [local irreducible] PacketEncode.reference PacketEncode.resultBytes

variable {i k : Input} {j : Nat} {pt qt : Vector UInt8 33} {keys keys' : SessionKeys}
    {sig sig' : ByteArray} {out other : Output}

structure SendPublic (i k : Input) (j : Nat) : Prop extends EncoderPublic i k j where
  capacity : i.send.capacity = k.send.capacity
  used : i.send.used = k.send.used

theorem wire_length (vi : i.Valid) (wi : waiting i = some j)
    (ok : PacketEncode.reference (packet i j pt keys sig) = .ok out) :
    out.wire.size = 39 + (131 + (attached i).size) + ((packet i j pt keys sig).message.size + 16) := by
  have ready := packet_ready (pub := pt) (k := keys) (sig := sig) vi wi
  obtain ⟨ref,len,_⟩ := PacketEncode.native_reference ready
  cases Except.ok.inj (ok.symm.trans ref)
  exact len

theorem SendPublic.wire_size (pub : SendPublic i k j)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some j) (wk : waiting k = some j)
    (left : PacketEncode.reference (packet i j pt keys sig) = .ok out)
    (right : PacketEncode.reference (packet k j qt keys' sig') = .ok other) :
    out.wire.size = other.wire.size := by
  rw [wire_length vi wi left,wire_length vk wk right,pub.toEncoderPublic.record,
    pub.message.size pt qt keys keys' sig sig']

end Discv5.OnWhoareyou
