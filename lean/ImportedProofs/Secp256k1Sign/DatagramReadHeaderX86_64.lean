import ImportedProofs.Secp256k1Sign.DatagramHeader
import ImportedProofs.Secp256k1Sign.DatagramSelectedX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Crypto.X86_64 (byteView byteView_read64)
open Discv5.PacketDecode.X86_64 (HeaderEncoding)

theorem view_header {m : Mem} {p : Word} {h : PacketDecode.Header}
    (e : HeaderEncoding m p h) : HeaderBytes (byteView m) p h := by
  refine ⟨e.iv,e.nonce,(byteView_read64 _ _).symm.trans e.flag,?_,e.associated⟩
  have auth := e.authentication
  cases a : h.authdata <;> rw [a] at auth
  · exact auth
  · exact ⟨auth.1,(byteView_read64 _ _).symm.trans auth.2⟩
  · exact auth

variable {g : PacketDecode.X86_64.Program} {c : DecodeSite} {i : Input} {s t : Cpu}

theorem Decoded.header {a : DecodeEntry g c i s}
    {env tick xs} (run : Decoded a env tick xs t)
    {d : Delivery} (yes : reference i = some d) :
    HeaderBytes (byteView t.mem) c.header d.header := by
  have decoded := ((delivery i d).mp yes).1
  rw [← a.header]
  exact view_header (run.result.encoding _ decoded)

end Discv5.OnDatagram.X86_64
