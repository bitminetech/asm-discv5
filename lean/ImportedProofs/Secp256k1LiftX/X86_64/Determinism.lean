import ImportedProofs.Secp256k1LiftX.X86_64.FirstReturn

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.FieldReplay (fetch)
open Crypto.X86_64.Linked (LinkedSchedule)

set_option maxRecDepth 18000 in
private theorem disjoint_routines (r q : Routine) (different : r ≠ q) :
    r.offset + byteLength r.bytes ≤ q.offset ∨ q.offset + byteLength q.bytes ≤ r.offset := by
  cases r <;> cases q <;> first | exact (different rfl).elim | decide +kernel

private theorem fetch_unique {r q : Routine} {base : Val} {s : Cpu} {i j : Instr}
    (a : fetch r.decoder r.bytes (r.address base) s = some i)
    (b : fetch q.decoder q.bytes (q.address base) s = some j) : r = q ∧ i = j := by
  have same : r = q := by
    by_contra different
    obtain ⟨off, fit, pc⟩ := fetch_location a
    obtain ⟨other, fitOther, pcOther⟩ := fetch_location b
    have spans := routine_fits r
    have spansOther := routine_fits q
    have indices : r.offset + off = q.offset + other := by
      have words : BitVec.ofNat 64 (r.offset + off) = BitVec.ofNat 64 (q.offset + other) := by bv_omega
      have numbers := congrArg BitVec.toNat words
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r.offset + off < 2^64),
        Nat.mod_eq_of_lt (by omega : q.offset + other < 2^64)] using numbers
    rcases disjoint_routines r q different with left | right <;> omega
  subst q
  exact ⟨rfl, Option.some.inj (a.symm.trans b)⟩

theorem schedule_prefix {base continuation : Val} {a : Authority} {scope : BorrowScope}
    {env : Environment scope} {tick : Nat} {s out : Cpu} {events : List Event}
    (valid : (linkedImage ({s with rip := base} : Cpu)).Valid)
    (outside : ¬(linkedImage ({s with rip := base} : Cpu)).Contains continuation)
    (complete : LinkedSchedule (family base) a env tick s events out)
    (returned : out.rip = continuation) :
    ∀ {otherEvents otherOut}, LinkedSchedule (family base) a env tick s otherEvents otherOut →
      otherEvents <+: events ∧ (otherOut.rip = continuation → otherEvents = events ∧ otherOut = out) := by
  induction complete with
  | nil =>
    intro otherEvents otherOut other
    cases other with
    | nil => exact ⟨List.prefix_rfl, fun _ => ⟨rfl, rfl⟩⟩
    | step live fetched form seen permissions later =>
      have inside := fetch_inside (base := base) (by exact valid) fetched
      exact (outside (returned ▸ inside)).elim
  | @step tick s out r i events data live fetched form seen grants later ih =>
    intro otherEvents otherOut other
    cases other with
    | nil =>
      have wherePC := fetch_inside (base := base) (by exact valid) fetched
      exact ⟨List.nil_prefix, fun eq => (outside (eq ▸ wherePC)).elim⟩
    | step liveOther fetchedOther formOther seenOther grantsOther laterOther =>
      obtain ⟨same, op⟩ := fetch_unique fetched fetchedOther
      cases same
      cases op
      have observations := Option.some.inj (seen.symm.trans seenOther)
      cases observations
      obtain ⟨prior, done⟩ := ih valid outside returned laterOther
      obtain ⟨suffix, joins⟩ := prior
      refine ⟨⟨suffix, congrArg (_ :: ·) joins⟩, fun returns => ?_⟩
      obtain ⟨equal, endpoint⟩ := done returns
      exact ⟨congrArg (_ :: ·) equal, endpoint⟩


/-- Every execution from the same state either stops at the same prefix
boundary or continues along the unique decoded suffix. -/
theorem schedule_suffix {base continuation : Val} {a : Authority} {scope : BorrowScope}
    {env : Environment scope} {tick : Nat} {s out : Cpu} {events : List Event}
    (valid : (linkedImage ({s with rip := base} : Cpu)).Valid)
    (outside : ¬(linkedImage ({s with rip := base} : Cpu)).Contains continuation)
    (complete : LinkedSchedule (family base) a env tick s events out)
    (returned : out.rip = continuation) :
    ∀ {otherEvents otherOut}, LinkedSchedule (family base) a env tick s otherEvents otherOut →
      ∃ tail, events = otherEvents ++ tail ∧
        LinkedSchedule (family base) a env (tick + otherEvents.length) otherOut tail out := by
  induction complete with
  | nil =>
    intro otherEvents otherOut other
    cases other with
    | nil => exact ⟨[], rfl, by simpa using LinkedSchedule.nil _ _⟩
    | step _ fetched _ _ _ _ =>
      have inside := fetch_inside (base := base) (by exact valid) fetched
      exact (outside (returned ▸ inside)).elim
  | @step tick s out r i events data live fetched form seen grants later ih =>
    intro otherEvents otherOut other
    cases other with
    | nil => exact ⟨_, rfl, by simpa using LinkedSchedule.step live fetched form seen grants later⟩
    | step _ otherFetch _ otherData _ otherRest =>
      obtain ⟨eq, iEq⟩ := fetch_unique fetched otherFetch
      cases eq
      cases iEq
      have observed := Option.some.inj (seen.symm.trans otherData)
      cases observed
      obtain ⟨tail, eq, suffix⟩ := ih valid outside returned otherRest
      refine ⟨tail, congrArg (_ :: ·) eq, ?_⟩
      simpa only [List.length_cons, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm] using suffix

end Discv5.Imported.Secp256k1LiftX.X86_64
