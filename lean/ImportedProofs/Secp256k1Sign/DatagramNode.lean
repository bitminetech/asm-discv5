import ImportedProofs.Secp256k1Sign.DatagramPrefix

namespace Discv5.OnDatagram

open Arm64 (Memory)
open OnWhoareyou (Copied)
open Crypto.ARM64.Imported (read8_write64_outside_ne read8_write8)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open RecordBuild.Change (window)

set_option maxHeartbeats 3200000
set_option maxRecDepth 38000
attribute [local irreducible] Memory.read8 Memory.read64 Memory.write64

variable {b : Buffers} {i : Input} {pa : Word → Word} {m n u t : Memory}

theorem CopySpace.node (space : CopySpace b i pa) (k : Fin 32) :
    OutsideCopies b pa (b.state + 72 + BitVec.ofNat 64 k.val) := by
  rintro _ ⟨j,rfl,hj⟩
  exact space.distinct _ (.inr ⟨k.val,k.isLt,rfl⟩) j (by omega)

theorem CopySpace.node_value (space : CopySpace b i pa) (valid : i.Valid)
    (data : Encoded b i m.read8)
    (first : Copied pa m.read8 n.read8 (b.scratch+32) (b.event+16) 32)
    (second : Copied pa u.read8 t.read8 (b.scratch+8104) (b.event+56) i.packet.size)
    (k : Fin 32)
    (staged : let q := b.state + 72 + BitVec.ofNat 64 k.val
      u.read8 q = (packetMemory (normalize n b.scratch) b).read8 q) :
    t.read8 (b.state + 72 + BitVec.ofNat 64 k.val) = i.node[k].toBitVec :=
  ((space.node k).keep valid first staged second).trans (data.node k)

end Discv5.OnDatagram
