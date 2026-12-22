import ImportedProofs.Secp256k1Sign.DatagramDelivery
import ImportedProofs.Secp256k1Sign.DatagramReadHeaderARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

variable {g : Decoder} {l : LinkLayout} {base sp : Word}
  {b : Buffers} {i : Input} {s t u : State}

theorem Decoded.handed {a : DecodeEntry g (decodeSite l base b sp) i s}
    {env tick xs} (run : Decoded a env tick xs t)
    (pass : Selected base sp b i t u) (v : i.Valid) (store : Stored b i t.mem)
    {d : Delivery} (yes : reference i = some d) :
    Delivered b i d ((dispatchTo l d.destination u).mem) := by
  have fields := run.header yes
  have ready := delivered yes v store fields
  obtain ⟨_,_,_,_,_,mem,_⟩ := pass.called yes l
  rw [mem]
  exact ready

end Discv5.OnDatagram.ARM64
