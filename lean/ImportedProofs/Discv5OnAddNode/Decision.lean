import ImportedProofs.Discv5OnAddNode.Provenance
import Proofs.Discv5OnAddNodePublication

namespace Discv5.OnAddNode
open Discv5.ENRDecode (CheckedRecord Outcome decompressKey verifySignature)

def accepted (wire : ByteArray) := selected decompressKey verifySignature wire

def statusWord : Outcome → BitVec 64
  | .bufferTooSmall => 1
  | .invalidRecord => 4
  | .checked _ => 0

structure Decoded (wire : ByteArray) (status : BitVec 64) (out : Octets) : Prop where
  skip : status ≠ 0#64 → accepted wire = none
  admit : status = 0#64 → ∃ r, accepted wire = some r ∧ Published out r

variable {wire : ByteArray} {out : Octets} {status : BitVec 64}

theorem decoder_decision (small : wire.size ≤ 300)
    (result : status = statusWord (ENRDecode.reference 10240 wire))
    (publish : ∀ r, ENRDecode.reference 10240 wire = .checked r →
      ∃ bytes, r.publish = .ok bytes ∧ Slice out 0 bytes) :
    Decoded wire status out := by
  have choice : accepted wire = match ENRDecode.reference 10240 wire with
      | .checked r => some r
      | _ => none := by
    rw [accepted,selected,if_neg (Nat.not_lt.mpr small)]
    rfl
  cases outcome : ENRDecode.reference 10240 wire with
  | checked r =>
    rw [outcome] at result choice
    have ok : selected decompressKey verifySignature wire = some r := choice
    obtain ⟨bytes,eq,written⟩ := publish r outcome
    have pub := published (authentication (selection.mp ok).2.2).keySize eq written
    exact ⟨fun bad => False.elim (bad result),fun _ => ⟨r,ok,pub⟩⟩
  | invalidRecord | bufferTooSmall =>
    rw [outcome] at result choice
    refine ⟨fun _ => choice,?_⟩
    intro zero
    rw [result] at zero
    contradiction

theorem Decoded.omit (d : Decoded wire status out) (bad : status ≠ 0#64) (table : NodeAdd.Table) :
    reference decompressKey verifySignature table wire = .omit := by
  have none := d.skip bad
  unfold accepted at none
  rw [reference,none]

end Discv5.OnAddNode
