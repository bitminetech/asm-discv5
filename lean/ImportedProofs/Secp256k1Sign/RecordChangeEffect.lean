import ImportedProofs.Secp256k1Sign.RecordChangeAction
import ImportedProofs.Secp256k1Sign.RecordChangeContext

namespace Discv5.RecordBuild.Change

open Arm64 (Memory)
open Discv5.Baseline (Address)
open Discv5.RecordChange (action)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxHeartbeats 3000000
set_option maxRecDepth 34000
attribute [local irreducible] RecordBuild.reference signRecord build change wire

/-- The caller can read the new state and the exact reserved action, or
    resume with every state and action byte intact after rejection. -/
structure Effect (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (m n : Memory) (base buffer : Address) (capacity used : Nat) : Prop where
  post : Outcome x req sk key (stateAt m base) (stateAt n base) used
    ((wire x req.writes sk).map (action used))
  next : StateInput n base (RecordChange.reference x key req.writes used).1 sk
  prior : ∀ j < 24 + used, j < 16 ∨ 24 ≤ j → window n.read8 buffer j = window m.read8 buffer j
  output : match wire x req.writes sk with
    | none => ∀ j < capacity, window n.read8 buffer j = window m.read8 buffer j
    | some bs => Appended n.read8 buffer used bs ∧ used + EmitRecord.length bs.size + 24 ≤ capacity

variable {x : Input} {req : Request} {sk other : Vector UInt8 32} {key alt : Fn}
    {m n u v : Memory} {base buffer : Address} {capacity used : Nat}
    {saved : StateBytes} {bs : ByteArray}

theorem Effect.rejected (original : StateInput m base x sk) (val : key.val = ofBytesBE sk.toList)
    (room : 328 ≤ capacity - 24 - used)
    (out : Outcome x req sk key (stateAt m base) (stateAt n base) used none)
    (intact : ∀ j < capacity, window n.read8 buffer j = window m.read8 buffer j) :
    Effect x req sk key m n base buffer capacity used := by
  have empty : wire x req.writes sk = none := by
    have agree := out.agreement
    rw [reference_result key val] at agree
    cases h : wire x req.writes sk with
    | none => rfl
    | some bytes => simp [h] at agree
  obtain ⟨same,old⟩ := out.rollback rfl
  refine ⟨?_,?_,fun j hj _ => intact j (by omega),?_⟩
  · rw [empty];exact out
  · rw [out.agreement];simp only [same]
    exact input_frame original (fun j hj _ => old j hj)
  · rw [empty];exact intact

theorem Effect.committed (original : StateInput m base x sk) (val : key.val = ofBytesBE sk.toList)
    (room : 328 ≤ capacity - 24 - used) (ordered : Ordered x) (valid : req.Valid)
    (accepted : ∃ stage, BuildStart x req sk (stateAt m base) saved stage base)
    (out : Outcome x req sk key (stateAt m base) (stateAt n base) used (some (action used bs)))
    (prior : ∀ j < 24 + used, j < 16 ∨ 24 ≤ j → window n.read8 buffer j = window m.read8 buffer j)
    (written : Appended n.read8 buffer used bs) :
    Effect x req sk key m n base buffer capacity used := by
  have encoded := out.emitted val
  refine ⟨?_,?_,prior,?_⟩
  · rw [encoded];exact out
  · rw [out.agreement]
    exact out.next_input original ordered valid (fun _ _ => accepted)
  · rw [encoded]
    have size := (signed_record ordered (Request.valid_writes valid) encoded).2.2.2.1
    refine ⟨written,?_⟩
    unfold EmitRecord.length EmitRecord.dataOffset
    omega

theorem Effect.agree (left : Effect x req sk key m n base buffer capacity used)
    (right : Effect x req other alt u v base buffer capacity used)
    (a : key.val = ofBytesBE sk.toList) (b : alt.val = ofBytesBE other.toList)
    (release : Release x req sk other) :
    RecordChange.reference x key req.writes used = RecordChange.reference x alt req.writes used ∧
    ∀ bytes, wire x req.writes sk = some bytes →
      (∀ j < 8, window n.read8 (buffer + 16) j = window v.read8 (buffer + 16) j) ∧
      ∀ j < EmitRecord.length bytes.size, window n.read8 (buffer + BitVec.ofNat 64 (24 + used)) j =
        window v.read8 (buffer + BitVec.ofNat 64 (24 + used)) j := by
  obtain ⟨out,state⟩ := left.post.public right.post a b release
  refine ⟨by rw [left.post.agreement,right.post.agreement,state,out],?_⟩
  intro bytes yes
  have first := left.output
  have second := right.output
  rw [← release.wire_eq] at second
  rw [yes] at first second
  exact Appended.public first.1 second.1

end Discv5.RecordBuild.Change
