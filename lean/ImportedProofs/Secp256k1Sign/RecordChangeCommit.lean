import ImportedProofs.Secp256k1Sign.RecordChangeJournal
import Reference.Discv5RecordChange
import Models.Discv5RecordChange

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Discv5.RecordChange (Call action)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EntrySet (Entry)
open Arm64 (Memory)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
attribute [local irreducible] RecordBuild.reference signRecord build change

variable {x : Input} {sk : Vector UInt8 32} {ws : List Entry}
    {before saved : StateBytes} {m n : Memory} {base rc : Address}
    {capacity used : Nat}

def Request.setter : Request → Call
  | .entry _ => .entry
  | _ => .endpoint

def plan (x : Input) (req : Request) (sk : Vector UInt8 32) : List Call :=
  [.save,req.setter] ++
    if full x req.writes then [.restore] else
      [.build,if (RecordBuild.reference (next x req.writes) sk).1 = 0 then .emit else .restore]

theorem plan_public (req : Request) {other : Vector UInt8 32}
    (release : full x req.writes = false →
      (RecordBuild.reference (next x req.writes) sk).1 =
      (RecordBuild.reference (next x req.writes) other).1) :
    plan x req sk = plan x req other := by
  unfold plan
  cases h : full x req.writes with
  | true => rfl
  | false => rw [release h]

theorem reference_result (key : Fn) (val : key.val = ofBytesBE sk.toList) :
    RecordChange.reference x key ws used =
      ((result x ws sk).1, (wire x ws sk).map (action used)) := by
  have fits : ofBytesBE sk.toList < Fn.modulus := val ▸ key.isLt
  have keyEq : (⟨ofBytesBE sk.toList,fits⟩ : Fn) = key := Fin.ext val.symm
  have h := ethlib_change x ws sk fits
  rw [keyEq] at h
  unfold RecordChange.reference
  cases hc : change x key ws with
  | error err =>
    rw [hc] at h
    change result x ws sk = (x,none) at h
    rw [h]
    cases hw : wire x ws sk with
    | none => rfl
    | some bs =>
      rw [result,hw] at h
      have impossible : some bs = none := congrArg Prod.snd h
      contradiction
  | ok pair =>
    obtain ⟨after,out⟩ := pair
    rw [hc] at h
    change result x ws sk = (after,out) at h
    rw [h]
    cases hw : wire x ws sk <;> rw [result,hw] at h <;> cases h <;> rfl

/-- The postcondition common to all three RecordBuild invocations determines
    every byte of the state prefix, including the old record's unused tail. -/
theorem build_bytes (pub : PublicationResult m n base rc x sk) :
    EndResult m n base rc x sk := by
  refine ⟨pub.1,fun i hi => ?_⟩
  by_cases zero : rc = 0
  · obtain ⟨bs,_,_,ok,_,_,_,_,_,_,size,data,rest⟩ := pub.2.2 zero
    rw [ok]
    by_cases head : 184 ≤ i ∧ i < 192
    · let j : Fin 8 := ⟨i-184,by omega⟩
      rw [show i = 184 + j.val by dsimp [j]; omega,record_length]
      exact size j
    by_cases body : 192 ≤ i ∧ i < 192 + bs.size
    · let j : Fin bs.size := ⟨i-192,by omega⟩
      rw [show i = 192 + j.val by dsimp [j]; omega,record_byte]
      exact data j
    rw [outside _ _ i (by omega)]
    exact rest _ hi (by omega)
  · have bad : (RecordBuild.reference x sk).1 ≠ 0 := by
      intro h
      exact zero (pub.1.trans (by rw [h];rfl))
    rw [unchanged x sk _ bad]
    exact (pub.2.1 zero).2 _ hi

/-- On a failed build the wrapper still has to undo the sequence increment
    and restore its snapshot. On success the cached bytes can be passed to
    EmitRecord, whose reference must accept this exact reservation. -/
def Resume (before saved : StateBytes) (x : Input) (ws : List Entry) (sk : Vector UInt8 32)
    (capacity used : Nat) (after : StateBytes) (rc : Address) : Prop :=
  (rc ≠ 0 → wire x ws sk = none ∧ Sequence after (next x ws).seq ∧
    ∀ prior final, Same prior (writeSeq x.seq after) → Restore prior saved final →
      Same final before) ∧
  (rc = 0 → ∃ bs sig, wire x ws sk = some bs ∧ bs.size ≤ 300 ∧
    Same after (state before x ws sk) ∧
    ((next x ws).record sig).encode = .ok bs ∧
    EmitRecord.reference capacity used ((next x ws).record sig) = some (action used bs) ∧
    used + EmitRecord.length bs.size + 24 ≤ capacity)

theorem resume (room : full x ws = false) (space : 328 ≤ capacity - 24 - used)
    (seq : Sequence before x.seq) (backup : Snapshot before saved)
    (staged : Same (stateAt m base) (prepared before x ws))
    (pub : PublicationResult m n base rc (next x ws) sk) :
    Resume before saved x ws sk capacity used (stateAt n base) rc := by
  have effect := (build_bytes pub).2
  have changed : wire x ws sk = (RecordBuild.reference (next x ws) sk).2 := by
    simp only [wire,room,Bool.false_eq_true,if_false]
  constructor
  · intro bad
    have empty : (RecordBuild.reference (next x ws) sk).2 = none := by
      rcases outcomes (next x ws) sk with h | ⟨bs,h⟩
      · exact h.2
      · exact (bad (pub.1.trans (by rw [h];rfl))).elim
    have kept : Sequence (stateAt n base) (next x ws).seq := by
      intro j hj
      rw [(pub.2.1 bad).2 _ (by omega),staged _ (by omega),prepared,writeSeq,if_pos (by omega),
        Nat.add_sub_cancel_left]
    exact ⟨changed.trans empty,kept,fun _ _ dec restore =>
      reject_signature seq backup staged (pub.2.1 bad).2 dec restore⟩
  · intro zero
    obtain ⟨bs,_,sig,ok,small,_,_,_,_,encoded,_⟩ := pub.2.2 zero
    have yes : wire x ws sk = some bs := changed.trans (congrArg Prod.snd ok)
    rw [ok] at effect
    refine ⟨bs,sig,yes,small,publication yes staged effect,encoded,action_fits space small encoded,?_⟩
    unfold EmitRecord.length EmitRecord.dataOffset
    omega

end Discv5.RecordBuild.Change
