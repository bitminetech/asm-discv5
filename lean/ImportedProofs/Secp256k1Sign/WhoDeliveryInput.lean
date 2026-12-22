import ImportedProofs.Secp256k1Sign.WhoComparable

namespace Discv5.OnWhoareyou

open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.Baseline (Address)

structure DeliveryInput (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (code : Address → Prop) : Prop where
  valid : i.Valid
  pending : waiting i = some j.val
  point : publicKey (ephemeral i) = some pt
  derived : DeriveKeys.reference (derivation i j.val) = some keys
  signed : IDSign.reference (signing i pt) = .ok sig
  counts : RequestsResend.Counts i.layout i.mem
  space : RequestDispatch.Space i.layout i.send code
  nested : RequestDispatch.Space (forResend i).layout i.send code

variable {i k : Input} {j : Fin 32} {pt : Vector UInt8 33} {keys : SessionKeys}
    {sig : ByteArray} {code : Address → Prop}

theorem DeliveryInput.send (h : DeliveryInput i j pt keys sig code) (pub : Public i k) :
    SendPublic i k j.val :=
  pub.send j h.pending pt keys sig h.point h.derived h.signed

theorem DeliveryInput.scan (h : DeliveryInput i j pt keys sig code) {out : PacketEncode.Output}
    (encoded : PacketEncode.reference (packet i j.val pt keys sig) = .ok out) :
    ScanInput i j keys out code :=
  ⟨h.space.valid,h.nested,h.counts,h.pending,pt,sig,h.point,h.derived,h.signed,encoded⟩

end Discv5.OnWhoareyou
