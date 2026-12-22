import ImportedProofs.Secp256k1Sign.DatagramCopies
import ImportedProofs.Secp256k1Sign.DatagramPreserveX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Discv5.Copy.X86_64
open Crypto.X86_64 (byteView byteView_read)

theorem byte_reader (s : Cpu) : (byteView s.mem).read8 = s.mem.read := by
  funext p
  rw [byteView_read]

variable {l : LinkLayout} {base sp : Word} {b : Buffers} {i : Input}
  {s t u v : Cpu} {f g : Grants} {xs ys}

theorem copies (valid : i.Valid) (space : CopySpace b i id)
    (data : Encoded b i (byteView s.mem).read8)
    (entry : MoveEntry (b.fromSite (target l base .copyEndpoint) (base+38) sp) f s)
    (first : Completed s t xs)
    (setup : byteView u.mem =
      (packetMemory (normalize (byteView t.mem) b.scratch) b).write64 sp (base+109))
    (separate : ∀ q, source b i q ∨ retained b q → ∀ j : Fin 8, q ≠ sp + BitVec.ofNat 64 j.val)
    (next : MoveEntry (b.dataSite (target l base .copyPacket) (base+109) sp i.packet.size) g u)
    (second : Completed u v ys) :
    Stored b i (byteView v.mem) := by
  refine space.both (n := (byteView t.mem)) (u := (byteView u.mem)) valid data ?_ ?_ ?_
  · rw [byte_reader,byte_reader]
    exact (entry.result first).1
  · rw [setup]
    exact StagedView.push _ _ _ separate
  · rw [byte_reader,byte_reader]
    exact (next.result second).1

end Discv5.OnDatagram.X86_64
