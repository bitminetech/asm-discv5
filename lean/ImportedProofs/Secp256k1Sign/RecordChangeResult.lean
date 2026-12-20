import ImportedProofs.Secp256k1Sign.RecordChangeTable

namespace Discv5.RecordBuild.Change

open Discv5.EntrySet (Entry)
open Discv5.SetEndpoint (KeyBefore RawTable rawUpdate)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Imported.Secp256k1Sign.Supplier (report record_call)
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
attribute [local irreducible] RecordBuild.reference signRecord build

variable {x : Input} {sk : Vector UInt8 32} {writes : List Entry}

/-- The node's operation has no status result. A rejected update, failed
signature or oversized record leaves the old input in force. -/
def wire (x : Input) (writes : List Entry) (sk : Vector UInt8 32) :=
  if full x writes then none else (RecordBuild.reference (next x writes) sk).2

def result (x : Input) (writes : List Entry) (sk : Vector UInt8 32) : Input × Option ByteArray :=
  match wire x writes sk with
  | none => (x,none)
  | some bs => (next x writes,some bs)

theorem ethlib_change (x : Input) (writes : List Entry) (sk : Vector UInt8 32)
    (fits : ofBytesBE sk.toList < Fn.modulus) :
    result x writes sk =
      (change x ⟨ofBytesBE sk.toList,fits⟩ writes).toOption.getD (x,none) := by
  have binding := (reference_eq (next x writes) sk).symm.trans (record_call (next x writes) sk fits)
  unfold result wire
  rw [binding]
  unfold full next change
  cases h : SetEndpoint.update x.entries writes with
  | mk failed entries =>
    cases failed with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, if_false]
      cases build ⟨x.seq+1,entries⟩ ⟨ofBytesBE sk.toList,fits⟩ with
      | error => rfl
      | ok bytes => cases bytes <;> rfl

theorem full_rollback (rejected : full x writes = true) :
    result x writes sk = (x,none) := by
  rw [result,wire,if_pos rejected]

theorem failed_rollback (bad : (RecordBuild.reference (next x writes) sk).1 ≠ 0) :
    result x writes sk = (x,none) := by
  cases h : full x writes with
  | true => exact full_rollback h
  | false =>
    rcases outcomes (next x writes) sk with ⟨_,empty⟩ | ⟨_,ok⟩
    · simp [result,wire,h,empty]
    · exact (bad (congrArg Prod.fst ok)).elim

theorem signed_record {bs : ByteArray} (before : Ordered x) (valid : ∀ e ∈ writes, e.Valid)
    (committed : wire x writes sk = some bs) :
    full x writes = false ∧ Ordered (next x writes) ∧
    RecordBuild.reference (next x writes) sk = (0,some bs) ∧ bs.size ≤ 300 ∧
    (payload (next x writes)).length ≤ 231 ∧
    ∃ (d : Fn) (sig : ByteArray), d.val = ofBytesBE sk.toList ∧
      signRecord (next x writes) d = .ok sig ∧ sig.size = 64 ∧
      ((next x writes).record sig).encode = .ok bs := by
  rw [wire] at committed
  split at committed
  · contradiction
  · rename_i room
    have ok := table_preserved before valid
    obtain ⟨zero,size,len,signed⟩ := success _ ok.1 _ _ committed
    exact ⟨Bool.eq_false_iff.mpr room,ok,Prod.ext zero committed,size,len,signed⟩

/-- Space for a complete maximum-size RECORD, including its common header,
length word and final alignment padding, is enough for every successful call. -/
theorem action_fits {bs : ByteArray} {capacity used : Nat} (space : 328 ≤ capacity - 24 - used)
    (small : bs.size ≤ 300) {enr : EthLib.Networking.Enr.Enr} (encode : enr.encode = .ok bs) :
    EmitRecord.reference capacity used enr = some
      ⟨⟨24+used,EmitRecord.length bs.size,used+EmitRecord.length bs.size,5⟩,bs⟩ := by
  have fits : EmitRecord.length bs.size ≤ capacity - Action.bufferHeader - used := by
    unfold EmitRecord.length EmitRecord.dataOffset Action.bufferHeader
    omega
  rw [EmitRecord.reference_encoded _ _ encode,Action.reference_fits fits]
  rfl

end Discv5.RecordBuild.Change
