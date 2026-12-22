import ImportedProofs.Secp256k1Sign.DatagramHeader
import ImportedProofs.Secp256k1Sign.DatagramSelectedRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open LeanRV64D
open Discv5.PacketDecode.RISCV64 (HeaderEncoding)

theorem view_header {m : Arm64.Memory} {p : Word} {h : PacketDecode.Header}
    (e : HeaderEncoding m p h) : HeaderBytes m p h := by
  refine ⟨e.iv,e.nonce,e.flag,?_,e.associated⟩
  have auth := e.authentication
  cases a : h.authdata <;> rw [a] at auth
  · exact auth
  · exact auth
  · exact auth

variable {g : Decoder} {c : DecodeSite} {i : Input} {s t : CPU} {m : RegisterMachine}

theorem Decoded.header {a : DecodeEntry g c i s m}
    {plan ops xs n} (run : Decoded a plan ops xs n t)
    {d : Delivery} (yes : reference i = some d) :
    HeaderBytes t.mem c.header d.header := by
  have decoded := ((delivery i d).mp yes).1
  obtain ⟨_,_,_,res⟩ := run.full.result
  change (match PacketDecode.reference i.node i.packet with
    | none => t.reg 10 = 6#64
    | some h => t.reg 10 = 0#64 ∧ HeaderEncoding t.mem (s.reg 12) h) at res
  rw [decoded] at res
  rw [← a.header]
  exact view_header res.2

end Discv5.OnDatagram.RISCV64
