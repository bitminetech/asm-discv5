import ImportedProofs.Secp256k1Sign.DatagramDelivery
import ImportedProofs.Secp256k1Sign.DatagramReadHeaderRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open LeanRV64D
variable {g : Decoder} {l : LinkLayout} {base sp : Word}
  {b : Buffers} {i : Input} {s t u : CPU} {m : RegisterMachine}

theorem Decoded.handed {a : DecodeEntry g (decodeSite l base b sp) i s m}
    {plan ops xs n} (run : Decoded a plan ops xs n t)
    (pass : Selected base sp b i t u) (v : i.Valid) (store : Stored b i t.mem)
    {d : Delivery} (yes : reference i = some d) :
    Delivered b i d ((dispatchTo l base d.destination u).mem) := by
  have fields := run.header yes
  have ready := delivered yes v store fields
  obtain ⟨_,_,_,_,_,mem⟩ := pass.called yes l
  rw [mem]
  exact ready

end Discv5.OnDatagram.RISCV64
