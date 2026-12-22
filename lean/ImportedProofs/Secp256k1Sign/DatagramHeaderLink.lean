import ImportedProofs.Secp256k1Sign.DatagramHeader
import ImportedProofs.Secp256k1Sign.DatagramHandshakeLink

namespace Discv5.OnDatagram

variable {m : Arm64.Memory} {p : Word}

def HeaderBytes.handshake {i : Input} {d : Delivery} {id sig key record}
    (bytes : HeaderBytes m p d.header) (yes : reference i = some d)
    (hs : d.header.authdata = .handshake id sig key record) (base : OnHandshake.Input) :
    OnHandshake.Decoded (handshakeInput i d id record (readHeader m p) base) := by
  have valid := (PacketDecode.reference_bounds ((delivery i d).mp yes).1).2
  rw [hs] at valid
  have auth := bytes.auth
  rw [hs,AuthBytes] at auth
  exact handshakeDecoded yes hs base (readHeader m p)
    (readHeader_slice 96 64 _ valid.1 (by decide) auth.2.1)
    (readHeader_slice 160 33 _ valid.2.1 (by decide) auth.2.2.1)

end Discv5.OnDatagram
