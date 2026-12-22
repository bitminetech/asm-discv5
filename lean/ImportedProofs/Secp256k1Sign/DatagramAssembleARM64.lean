import ImportedProofs.Secp256k1Sign.DatagramCopies
import ImportedProofs.Secp256k1Sign.DatagramPreserveARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Discv5.Copy.ARM64

variable {l : LinkLayout} {base sp : Word} {b : Buffers} {i : Input}
  {s t u v : State} {xs ys}

theorem copies (valid : i.Valid) (space : CopySpace b i id)
    (data : Encoded b i s.mem.read8)
    (entry : MoveEntry (b.fromSite (target l base .copyEndpoint) (base+52) sp) s)
    (first : Completed s t xs)
    (setup : u.mem = packetMemory (normalize t.mem b.scratch) b)
    (next : MoveEntry (b.dataSite (target l base .copyPacket) (base+120) sp i.packet.size) u)
    (second : Completed u v ys) :
    Stored b i v.mem := by
  refine space.both (n := t.mem) (u := u.mem) valid data ?_ ?_ ?_
  · exact (entry.result first).1
  · rw [setup]
    exact fun _ _ => rfl
  · exact (next.result second).1

end Discv5.OnDatagram.ARM64
