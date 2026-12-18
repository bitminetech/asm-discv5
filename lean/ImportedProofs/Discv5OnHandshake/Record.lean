import ImportedProofs.Discv5OnHandshake.Wire
import ImportedProofs.Discv5OnAddNode.Provenance
import Proofs.Discv5OnAddNodeAdmission

namespace Discv5.OnHandshake
open ENRDecode (decompressKey verifySignature CheckedRecord)
open OnAddNode (routed fields admitted decompressor_law)
variable {i : Input} {r : CheckedRecord}

theorem compared (r : CheckedRecord) (i : Input) :
    Reference.byteEqual (bytes r.nodeId) (bytes i.sender) 32 = 1 ↔ r.nodeId = i.sender := by
  rw [Reference.byteEqual_eq_one_iff]
  constructor
  · intro same
    apply Vector.ext
    intro k hk
    have eq := same k hk
    simp [bytes, hk] at eq
    exact congrArg UInt8.ofBitVec eq
  · intro same
    rw [same]
    exact fun _ _ => rfl

theorem selected_record (d : Decoded i)
    (ok : ENRDecode.reference 10240 i.record = .checked r) :
    OnAddNode.selected decompressKey verifySignature i.record = some r := by
  rw [OnAddNode.selected, if_neg (Nat.not_lt.mpr d.record_size.2)]
  unfold ENRDecode.reference ENRDecode.checkV4 at ok
  rw [ok]

theorem checked (d : Decoded i)
    (ok : ENRDecode.reference 10240 i.record = .checked r)
    (same : Reference.byteEqual (bytes r.nodeId) (bytes i.sender) 32 = 1) :
    ∃ h, resolve i = some (.supplied (routed i.record r h)) ∧
      OnAddNode.Admission i.record r (routed i.record r h)
        (BitVec.ofNat 64 r.record.seq.toNat) (fields r) := by
  have sel := selected_record d ok
  have size := (OnAddNode.authentication (OnAddNode.selection.mp sel).2.2).keySize
  have nonempty := (OnAddNode.valid_length sel).1.ne'
  refine ⟨size,?_,admitted decompressor_law sel size⟩
  simp only [resolve, if_neg nonempty, ok, if_pos ((compared r i).mp same), dif_pos size]

theorem mismatch (d : Decoded i)
    (ok : ENRDecode.reference 10240 i.record = .checked r)
    (bad : Reference.byteEqual (bytes r.nodeId) (bytes i.sender) 32 ≠ 1) :
    resolve i = none := by
  have nonempty := (OnAddNode.valid_length (selected_record d ok)).1.ne'
  simp only [resolve, if_neg nonempty, ok, if_neg (mt (compared r i).mpr bad)]

theorem malformed (nonempty : i.record.size ≠ 0)
    (bad : ENRDecode.reference 10240 i.record = .invalidRecord) : resolve i = none := by
  simp only [resolve, if_neg nonempty, bad]

theorem absent (empty : i.record.size = 0) : resolve i = (lookup i).map Source.cached := by
  rw [resolve,if_pos empty]

end Discv5.OnHandshake
