import ImportedProofs.Secp256k1Sign.DatagramRetain
import ImportedProofs.Secp256k1Sign.DatagramHandedX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Crypto.X86_64 (byteView byteView_read)
open Discv5.PacketDecode.X86_64 (stackRegion headerRegion NativeSchedule)

variable {g : PacketDecode.X86_64.Program} {l : LinkLayout} {base sp : Word}
  {b : Buffers} {i : Input} {s t : Cpu}

theorem Decoded.stored {a : DecodeEntry g (decodeSite l base b sp) i s}
    {env tick xs} (run : Decoded a env tick xs t) (v : i.Valid)
    (data : Stored b i (byteView s.mem)) (space : DecodeSpace b (stackRegion s))
    (peer : ∀ p, retained b p → ∀ j cpu, (env.memory j cpu).read p = cpu.mem.read p) :
    Stored b i (byteView t.mem) := by
  apply data.transfer v
  intro p hp
  have off : ¬ a.call.scope.exclusive p := by
    change ¬ ((headerRegion s).Contains p ∨ (stackRegion s).Contains p)
    rw [headerRegion,a.header]
    exact space.outside p hp
  have ran : NativeSchedule g a.authority env tick s xs t := run.ran
  rw [byteView_read,byteView_read]
  exact ran.unwritten a.entry.authorityScope p off (peer p hp)

end Discv5.OnDatagram.X86_64
