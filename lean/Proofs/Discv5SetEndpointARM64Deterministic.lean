import Proofs.Discv5SetEndpointARM64Run

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

set_option maxRecDepth 10500
set_option maxHeartbeats 1800000

theorem caller_at {s : State} (entry : Entry s) (i : Site) :
    (callerCode s).Contains (sitePC s.pc i) :=
  offset_in (entry.codeValid (callerCode s) (by simp [textRegions]))
    (by change 4*i.val<236; have := i.isLt; omega)

private theorem site_inj {base : Address} {i j : Site} (same : sitePC base i = sitePC base j) : i = j := by
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  have lent := i.isLt
  have right := j.isLt
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 4*i.val<2^64),
    Nat.mod_eq_of_lt (by omega : 4*j.val<2^64)] at eq
  exact Fin.ext (by omega)

private theorem child_before_caller {s : State} (entry : Entry s) (i : Site) :
    sitePC s.pc i ≠ entrySetPC s.pc ∧ sitePC s.pc i ≠ storeBEPC s.pc := by
  have above := entry.below
  have fit := i.isLt
  have endFit : s.pc.toNat+236 ≤ 2^64 := entry.codeValid (callerCode s) (by simp [textRegions])
  have n : (sitePC s.pc i).toNat = s.pc.toNat+4*i.val := by
    unfold sitePC
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 4*i.val<2^64),
      Nat.mod_eq_of_lt (by omega : s.pc.toNat+4*i.val<2^64)]
  constructor
  · intro eq
    rw [eq,entrySetPC,BitVec.toNat_sub_of_le (by change 656≤s.pc.toNat; omega)] at n
    change s.pc.toNat-656 = s.pc.toNat+4*i.val at n
    omega
  · intro eq
    rw [eq,storeBEPC,BitVec.toNat_sub_of_le (by change 5520≤s.pc.toNat; omega)] at n
    change s.pc.toNat-5520 = s.pc.toNat+4*i.val at n
    omega

private theorem callees_distinct (base : Address) : entrySetPC base ≠ storeBEPC base := by
  intro eq
  have sum := congrArg (fun a : Address => a-base) eq
  change base - 656#64 - base = base - 5520#64 - base at sum
  rw [BitVec.sub_eq_add_neg _ 656#64,BitVec.sub_eq_add_neg _ 5520#64,
    BitVec.add_comm base,BitVec.add_sub_cancel,BitVec.add_comm base,BitVec.add_sub_cancel] at sum
  cases sum

private theorem entry_start {s : State} (entry : Entry s) :
    (entryCode s).Contains (entrySetPC s.pc) := by
  have valid := entry.codeValid (entryCode s) (by simp [textRegions])
  simpa using (offset_in (i:=0) valid (by change 0<324; decide))

private theorem store_start {s : State} (entry : Entry s) :
    (storeCode s).Contains (storeBEPC s.pc) := by
  have valid := entry.codeValid (storeCode s) (by simp [textRegions])
  simpa using (offset_in (i:=0) valid (by change 0<28; decide))

private theorem same_store {base : Address} {s t u : State} {left right : List Discv5.StoreBE.ARM64.Observation}
    {n m : Nat} (a : Discv5.StoreBE.ARM64.Call base s t n left)
    (b : Discv5.StoreBE.ARM64.Call base s u m right) : t = u ∧ left = right := by
  obtain ⟨state,_,trace⟩ := Discv5.StoreBE.ARM64.retires_first_unique a.retires b.retires a.returns b.returns a.first b.first
  exact ⟨state,trace⟩

theorem replay_unique {initial s t u : State} (entry : Entry initial) {left right : List Event}
    (one : Replay initial.pc (continuation initial) s left t) (first : t.pc = continuation initial)
    (two : Replay initial.pc (continuation initial) s right u) (second : u.pc = continuation initial) :
    t = u ∧ left = right := by
  have awayEntry : entrySetPC initial.pc ≠ continuation initial := fun eq =>
    entry.returnOutside (entryCode initial) (by simp [textRegions]) (eq ▸ entry_start entry)
  have awayStore : storeBEPC initial.pc ≠ continuation initial := fun eq =>
    entry.returnOutside (storeCode initial) (by simp [textRegions]) (eq ▸ store_start entry)
  induction one generalizing u right with
  | done =>
    cases two with
    | done => exact ⟨rfl,rfl⟩
    | next _ _ inside _ _ _ => exact (inside first).elim
    | entrySet _ _ here _ _ _ _ => exact (awayEntry (here.symm.trans first)).elim
    | storeBE here _ _ _ _ => exact (awayStore (here.symm.trans first)).elim
  | next i live inside pc fetched _ ih =>
    cases two with
    | done => exact (inside second).elim
    | next j live' inside' pc' fetched' next =>
      have same := site_inj (pc.symm.trans pc')
      subst j
      obtain ⟨last,events⟩ := ih first next second
      exact ⟨last,congrArg (List.cons _) events⟩
    | entrySet _ _ here _ _ _ _ =>
      exact ((child_before_caller entry i).1 (pc.symm.trans here)).elim
    | storeBE here _ _ _ _ =>
      exact ((child_before_caller entry i).2 (pc.symm.trans here)).elim
  | entrySet i call here link ready native _ ih =>
    cases two with
    | done => exact (awayEntry (here.symm.trans second)).elim
    | next j _ _ pc _ _ => exact ((child_before_caller entry j).1 (pc.symm.trans here)).elim
    | entrySet _ _ _ _ _ other next =>
      obtain ⟨same,events⟩ := Discv5.EntrySet.ARM64.completed_unique ready native other
      cases same
      obtain ⟨last,tail⟩ := ih first next second
      exact ⟨last,by rw [events,tail]⟩
    | storeBE other _ _ _ _ => exact ((callees_distinct initial.pc) (here.symm.trans other)).elim
  | storeBE here link ready native _ ih =>
    cases two with
    | done => exact (awayStore (here.symm.trans second)).elim
    | next j _ _ pc _ _ => exact ((child_before_caller entry j).2 (pc.symm.trans here)).elim
    | entrySet _ _ other _ _ _ _ => exact ((callees_distinct initial.pc) (other.symm.trans here)).elim
    | storeBE _ _ _ other next =>
      obtain ⟨same,events⟩ := same_store native other
      cases same
      obtain ⟨last,tail⟩ := ih first next second
      exact ⟨last,by rw [events,tail]⟩

theorem completed_unique {s t u : State} (entry : Entry s) {left right : List Event}
    (a : Completed s t left) (b : Completed s u right) : t = u ∧ left = right :=
  replay_unique entry a.1 a.2.1 b.1 b.2.1

end Discv5.SetEndpoint.ARM64
