import ImportedProofs.Secp256k1Sign.DatagramHeader
import ImportedProofs.Secp256k1Sign.DatagramSelectedARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Discv5.PacketDecode.ARM64 (HeaderEncoding)

theorem view_header {m : Arm64.Memory} {p : Word} {h : PacketDecode.Header}
    (e : HeaderEncoding m p h) : HeaderBytes m p h := by
  refine ⟨e.iv,e.nonce,e.flag,?_,e.associated⟩
  have auth := e.authentication
  cases a : h.authdata <;> rw [a] at auth
  · exact auth
  · exact auth
  · exact auth

variable {g : Decoder} {c : DecodeSite} {i : Input} {s t : State}

theorem Decoded.header {a : DecodeEntry g c i s}
    {env tick xs} (run : Decoded a env tick xs t)
    {d : Delivery} (yes : reference i = some d) :
    HeaderBytes t.mem c.header d.header := by
  have decoded := ((delivery i d).mp yes).1
  rw [← a.header]
  exact view_header (run.result.encoded _ decoded)

end Discv5.OnDatagram.ARM64
