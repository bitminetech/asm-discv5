import ImportedProofs.Secp256k1Sign.RecordChangeSetter
import ImportedProofs.Secp256k1Sign.RecordChangeSequence

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Discv5.RecordChange (action)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
attribute [local irreducible] RecordBuild.reference signRecord build change

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {key : Fn}
    {before saved updated after prior final : StateBytes} {rc count : Address} {status : Option Address}
    {used capacity : Nat}

/-- The header, inactive table slots, and bytes beyond the new ENR length are
    included in this comparison. The caller must separately establish the
    output-buffer frame or discharge the EmitRecord call with the given cache. -/
structure Outcome (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (before final : StateBytes) (used : Nat) (emitted : Option EmitRecord.Record) : Prop where
  exactState : Same final (state before x req.writes sk)
  agreement : RecordChange.reference x key req.writes used = ((result x req.writes sk).1,emitted)
  ordered : Ordered (result x req.writes sk).1
  rollback : emitted = none → (result x req.writes sk).1 = x ∧ Same final before

theorem no_action (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (empty : wire x req.writes sk = none) (same : Same final before) :
    Outcome x req sk key before final used none := by
  have rollback : result x req.writes sk = (x,none) := by rw [result,empty]
  refine ⟨by rw [failure empty]; exact same,?_,?_,fun _ => ⟨by rw [rollback],same⟩⟩
  · rw [reference_result key val,empty]; rfl
  · rw [rollback]; exact ordered

theorem Setter.rollback (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (h : Setter x req.writes (slots before) (slots updated) status count)
    (encoded : ∀ j < 8, updated (496+j) = Action.littleByte count j)
    (frame : ∀ i < 2096, i < 496 ∨ 2040 ≤ i → updated i = before i)
    (bad : status ≠ some 0) (snapshot : Snapshot before saved)
    (restored : Restore updated saved final) :
    Outcome x req sk key before final used none := by
  obtain ⟨failed,_,same⟩ := h.rejected encoded frame bad snapshot restored sk
  exact no_action ordered val (by rw [wire,if_pos failed]) same

theorem Resume.undo (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (h : Resume before saved x req.writes sk capacity used after rc)
    (bad : rc ≠ 0) :
    Sequence after (x.seq+1) ∧
    (Same prior (writeSeq ((x.seq+1)-1) after) → Restore prior saved final →
      Outcome x req sk key before final used none) := by
  obtain ⟨empty,seq,rollback⟩ := h.1 bad
  refine ⟨seq,fun dec restore => no_action ordered val empty (rollback _ _ ?_ restore)⟩
  have cancel : x.seq+1-1 = x.seq := by
    apply UInt64.toBitVec_inj.mp
    exact Change.undo x req.writes
  rwa [cancel] at dec

theorem Resume.commit (ordered : Ordered x) (valid : req.Valid)
    (val : key.val = ofBytesBE sk.toList)
    (h : Resume before saved x req.writes sk capacity used after rc)
    (ok : rc = 0) :
    ∃ bs sig, Cached after bs ∧ ((next x req.writes).record sig).encode = .ok bs ∧
      EmitRecord.reference capacity used ((next x req.writes).record sig) = some (action used bs) ∧
      used + EmitRecord.length bs.size + 24 ≤ capacity ∧
      ∀ final, Same final after → Outcome x req sk key before final used (some (action used bs)) := by
  obtain ⟨bs,sig,yes,small,same,encoded,fit,space⟩ := h.2 ok
  refine ⟨bs,sig,cached yes same small,encoded,fit,space,fun final frame => ?_⟩
  refine ⟨fun i hi => (frame i hi).trans (same i hi),?_,?_,by simp⟩
  · rw [reference_result key val,yes]; rfl
  · rw [result,yes]
    exact table_preserved ordered (Request.valid_writes valid)

/-- The restore branch can be reached before signing or after the sequence
    decrement. In the former case the setter may have modified only part of
    the table. In the latter the signed cache must still be the old one. -/
inductive Rejection (x : Input) (req : Request) (sk : Vector UInt8 32)
    (before saved prior : StateBytes) : Prop
  | table {status count} :
      Setter x req.writes (slots before) (slots prior) status count →
      (∀ j < 8, prior (496+j) = Action.littleByte count j) →
      (∀ i < 2096, i < 496 ∨ 2040 ≤ i → prior i = before i) →
      status ≠ some 0 → Snapshot before saved → Rejection x req sk before saved prior
  | build {capacity used after rc} :
      Resume before saved x req.writes sk capacity used after rc → rc ≠ 0 →
      Same prior (writeSeq ((x.seq+1)-1) after) → Rejection x req sk before saved prior

theorem Rejection.finish (h : Rejection x req sk before saved prior)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (restored : Restore prior saved final) :
    Outcome x req sk key before final used none := by
  cases h with
  | table setter encoded frame bad snapshot =>
    exact setter.rollback ordered val encoded frame bad snapshot restored
  | build resumed bad dec =>
    obtain ⟨empty,_,rollback⟩ := resumed.1 bad
    have cancel : x.seq+1-1 = x.seq := UInt64.toBitVec_inj.mp (Change.undo x req.writes)
    rw [cancel] at dec
    exact no_action ordered val empty (rollback _ _ dec restored)

end Discv5.RecordBuild.Change
