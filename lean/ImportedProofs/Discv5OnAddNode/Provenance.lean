import ImportedProofs.Discv5ENRDecode.Reference
import Proofs.Discv5OnAddNodeProvenance

namespace Discv5.OnAddNode

open Discv5.Imported
open Discv5.ENRDecode (decompressKey verifySignature CheckedRecord)
open EthLib.Base.ByteOrder (ofBE ofBE_eq_foldl)

/-- The physical decoder uses the same SEC1 tag, coordinate order and prime
as the routing table's checked-record predicate. -/
theorem decompressor_law : PointLaw decompressKey := by
  intro key bytes ok
  obtain ⟨y, ylt, tag, xlt, parity, curve, output⟩ :=
    Secp256k1Decompress.reference_success ok
  have xeq : ofBE key.tail = Secp256k1Decompress.readCoordinate key.tail := ofBE_eq_foldl _
  dsimp only
  rw [xeq]
  refine ⟨y, ylt, tag, xlt, parity, ?_, output⟩
  unfold Secp256k1LiftX.rhs at curve
  rw [pow_two, pow_succ, pow_two] at curve
  exact curve

theorem decoder_provenance {wire : ByteArray} {r : CheckedRecord}
    (accepted : selected decompressKey verifySignature wire = some r) :
    ∃ size, NodeAdd.CheckedProvenance (routed wire r size) ∧
      NodeAdd.RoutingLayout r.record (fields r) r.ipv4 r.ipv6 r.udp4 r.udp6 ∧
      ∃ content, EthLib.Serialization.Rlp.encode r.record.content = .ok content ∧
        verifySignature r.publicKey.data.toList
          (EthLib.Cryptography.Hash.Keccak.keccak256 content).toArray.toList
          r.record.signature.data.toList = true := by
  have auth := authentication (selection.mp accepted).2.2
  exact ⟨auth.keySize, provenance decompressor_law accepted auth.keySize, routing auth, auth.signature⟩

end Discv5.OnAddNode
