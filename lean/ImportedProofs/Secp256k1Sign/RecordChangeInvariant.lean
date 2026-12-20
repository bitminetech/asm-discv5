import ImportedProofs.Secp256k1Sign.RecordChangeOriginal
import ImportedProofs.Secp256k1Sign.RecordChangeSchedule

namespace Discv5.RecordBuild.Change

open Arm64 (Memory)
open Discv5.Baseline (Address)
open AES128GHASH.RV64 (octets)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxHeartbeats 3200000
set_option maxRecDepth 35000
attribute [local irreducible] RecordBuild.reference signRecord build change

variable {x : Input} {req : Request} {sk other : Vector UInt8 32} {m n : Memory}
    {base : Address} {before saved : StateBytes} {key key' : Fn} {used : Nat}
    {emitted emitted' : Option EmitRecord.Record}

/-- The cache occupies a separate part of the state. Replacing its contents
    leaves the key, sequence and active entries readable for the next event. -/
theorem input_frame (data : StateInput m base x sk)
    (unchanged : ∀ i < 2096, i < 184 ∨ 492 ≤ i → stateAt n base i = stateAt m base i) :
    StateInput n base x sk := by
  refine ⟨data.valid,?_,?_,?_,?_⟩
  · rw [← data.secret]
    unfold octets
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    exact congrArg UInt8.ofBitVec (unchanged i (by omega) (by omega))
  · apply Sequence.word
    intro j hj
    exact (unchanged _ (by omega) (by omega)).trans (original_sequence data j hj)
  · rw [← data.count]
    apply congrArg BitVec.toNat
    apply encoded_count
    intro j hj
    rw [unchanged _ (by omega) (by omega),stateAt,BitVec.ofNat_add,← BitVec.add_assoc]
    exact read_count m (base + 496) j hj
  · have old := original_rows (source := m.read8) data (fun _ _ => rfl)
    exact old.table_slot data.valid (fun j lo hi => (unchanged j (by omega) (by omega)).symm)

theorem Outcome.next_input (post : Outcome x req sk key (stateAt m base) (stateAt n base) used emitted)
    (original : StateInput m base x sk) (ordered : Ordered x) (valid : req.Valid)
    (accepted : ∀ bs, wire x req.writes sk = some bs →
      ∃ staged, BuildStart x req sk (stateAt m base) saved staged base) :
    StateInput n base (result x req.writes sk).1 sk := by
  have same := post.exactState
  cases event : wire x req.writes sk with
  | none =>
    rw [result,event]
    rw [failure event] at same
    exact input_frame original (fun i hi _ => same i hi)
  | some bs =>
    obtain ⟨stage,start⟩ := accepted bs event
    have bound := (signed_record ordered (Request.valid_writes valid) event).2.2.2.1
    rw [result,event]
    apply input_frame start.input
    intro i hi outsideCache
    simp only [same i hi,state,event,start.staged i hi]
    exact outside _ _ _ (by omega)

theorem Resume.branch {capacity : Nat} {after : StateBytes} {rc : Address}
    (h : Resume before saved x req.writes sk capacity used after rc)
    (ordered : Ordered x) (valid : req.Valid) (room : full x req.writes = false)
    (status : rc = BitVec.ofNat 64 (RecordBuild.reference (next x req.writes) sk).1) :
    (route x req sk = .published ∧ rc = 0) ∨
    (route x req sk = .failed ∧ rc ≠ 0) := by
  by_cases ok : rc = 0
  · obtain ⟨bs,_,committed,_⟩ := h.2 ok
    have result := (signed_record ordered (Request.valid_writes valid) committed).2.2.1
    exact .inl ⟨by rw [route,room,result]; rfl,ok⟩
  · have failed : (RecordBuild.reference (next x req.writes) sk).1 ≠ 0 := by
      intro eq
      rw [eq] at status
      exact ok status
    exact .inr ⟨by simp [route,room,failed],ok⟩

theorem Outcome.public (left : Outcome x req sk key before saved used emitted)
    {first final : StateBytes} (right : Outcome x req other key' first final used emitted')
    (a : key.val = ofBytesBE sk.toList) (b : key'.val = ofBytesBE other.toList)
    (same : Release x req sk other) :
    emitted = emitted' ∧ (result x req.writes sk).1 = (result x req.writes other).1 := by
  have l := left.agreement
  have r := right.agreement
  rw [reference_result key a] at l
  rw [reference_result key' b] at r
  refine ⟨(congrArg Prod.snd l).symm.trans (Eq.trans ?_ (congrArg Prod.snd r)),?_⟩
  · rw [same.wire_eq]
  · rw [result,result,same.wire_eq]

end Discv5.RecordBuild.Change
