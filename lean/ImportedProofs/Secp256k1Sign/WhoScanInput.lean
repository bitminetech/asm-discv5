import ImportedProofs.Secp256k1Sign.WhoScanLoan
import ImportedProofs.Secp256k1Sign.WhoEffects

namespace Discv5.OnWhoareyou

open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.Baseline (Address)

structure ScanInput (i : Input) (j : Fin 32) (keys : SessionKeys)
    (out : PacketEncode.Output) (code : Address → Prop) : Prop where
  valid : i.layout.Valid i.send
  space : RequestDispatch.Space (forResend i).layout i.send code
  counts : RequestsResend.Counts i.layout i.mem
  pending : waiting i = some j.val
  packetProof : ∃ pt sig, publicKey (ephemeral i) = some pt ∧
    DeriveKeys.reference (derivation i j.val) = some keys ∧
    IDSign.reference (signing i pt) = .ok sig ∧
    PacketEncode.reference (packet i j.val pt keys sig) = .ok out

theorem ScanInput.space_with_saved {i : Input} {j : Fin 32} {keys : SessionKeys}
    {out : PacketEncode.Output} {code : Address → Prop} (h : ScanInput i j keys out code) :
    RequestDispatch.Space (forResend i).layout i.send (scanLoan i.layout code) :=
  scan_space h.valid h.space

end Discv5.OnWhoareyou
