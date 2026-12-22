import ImportedProofs.Secp256k1Sign.DatagramDelivery
import ImportedProofs.Secp256k1Sign.DatagramReadHeaderX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Crypto.X86_64 (byteView byteView_read)
variable {g : PacketDecode.X86_64.Program} {l : LinkLayout} {base sp : Word}
  {b : Buffers} {i : Input} {s t u : Cpu}

theorem Decoded.handed {a : DecodeEntry g (decodeSite l base b sp) i s}
    {env tick xs} (run : Decoded a env tick xs t)
    (pass : Selected base sp b i t u) (v : i.Valid) (store : Stored b i (byteView t.mem))
    {d : Delivery} (yes : reference i = some d)
    (hit : canonical (target l base d.destination.edge) = true)
    (sep : Apart b.scratch 65536 (sp-8) 8) :
    Delivered b i d (byteView (dispatchTo l d.destination u).mem) := by
  have fields := run.header yes
  have ready := delivered yes v store fields
  obtain ⟨_,_,_,_,_,mem,_⟩ := pass.called yes hit
  rw [mem]
  have view := pass.mem
  rw [afterStatus,yes] at view
  change byteView u.mem = reset (byteView t.mem) b.scratch at view
  rw [← view] at ready
  apply ready.preserved v
  intro j hj
  unfold RecordBuild.Change.window
  rw [byteView_read,byteView_read,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact sep j hj

end Discv5.OnDatagram.X86_64
