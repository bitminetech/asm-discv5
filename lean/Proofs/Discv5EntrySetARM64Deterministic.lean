import Proofs.Discv5EntrySetARM64Run

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

theorem site_inside {s : State} (entry : Entry s) (i : Site) : (code s).Contains (sitePC s.pc i) := by
  have fit := i.isLt
  exact offset_in (entry.codeValid _ (by simp [textRegions])) (by change 4 * i.val < 324; omega)

theorem child_inside {s : State} (entry : Entry s) : (copyCode s).Contains (copyPC s.pc) := by
  have region := entry.codeValid (copyCode s) (by simp [textRegions])
  simpa using offset_in (i:=0) region (by change 0 < 48; decide)

private theorem site_injective {base : Address} {i j : Site}
    (same : sitePC base i = sitePC base j) : i = j := by
  have diff := congrArg (fun a : Address => a - base) same
  change base + BitVec.ofNat 64 (4*i.val) - base = base + BitVec.ofNat 64 (4*j.val) - base at diff
  rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.add_comm base, BitVec.add_sub_cancel] at diff
  have ni := i.isLt
  have nj := j.isLt
  have math := congrArg BitVec.toNat diff
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4*i.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show 4*j.val < 2^64 by omega)] at math
  exact Fin.ext (by omega)

private theorem child_unique {s t u : State} {left right : List Discv5.Copy.ARM64.Observation}
    (a : Discv5.Copy.ARM64.Completed s t left) (b : Discv5.Copy.ARM64.Completed s u right) :
    t = u ∧ left = right := by
  have fact {base stop : Address} {s t u : State} {left right : List Discv5.Copy.ARM64.Observation}
      (a : Discv5.Copy.ARM64.Replay base stop s left t) (ha : t.pc = stop)
      (b : Discv5.Copy.ARM64.Replay base stop s right u) (hb : u.pc = stop) : t = u ∧ left = right := by
    induction a generalizing u right with
    | done =>
      cases b with
      | done => exact ⟨rfl,rfl⟩
      | next _ active _ _ => exact (active ha).elim
    | next _ active fetch _ ih =>
      cases b with
      | done => exact (active hb).elim
      | next _ _ fetched rest =>
        cases Option.some.inj (fetch.symm.trans fetched)
        obtain ⟨finish, trace⟩ := ih ha rest hb
        exact ⟨finish, congrArg (List.cons _) trace⟩
  exact fact a.1 a.2.1 b.1 b.2.1

theorem replay_unique {initial s t u : State} (entry : Entry initial) {left right : List Event}
    (one : Replay initial.pc (continuation initial) s left t) (first : t.pc = continuation initial)
    (two : Replay initial.pc (continuation initial) s right u) (second : u.pc = continuation initial) :
    t = u ∧ left = right := by
  have away : copyPC initial.pc ≠ continuation initial := fun eq =>
    entry.returnOutside (copyCode initial) (by simp [textRegions]) (eq ▸ child_inside entry)
  induction one generalizing u right with
  | done =>
    cases two with
    | done => exact ⟨rfl, rfl⟩
    | next _ _ internal _ _ _ => exact (internal first).elim
    | copy _ _ here _ _ _ => exact (away (here.symm.trans first)).elim
  | next i live internal pc fetch _ ih =>
    cases two with
    | done => exact (internal second).elim
    | next j live' internal' pc' fetch' rest =>
      have same := site_injective (pc.symm.trans pc')
      subst j
      obtain ⟨state, trace⟩ := ih first rest second
      exact ⟨state, congrArg (List.cons _) trace⟩
    | copy j candidate here _ _ _ =>
      exact (entry.codeDisjoint _ (pc ▸ site_inside entry i) (here ▸ child_inside entry)).elim
  | copy i candidate here jump native _ ih =>
    cases two with
    | done => exact (away (here.symm.trans second)).elim
    | next j _ _ pc _ _ =>
      exact (entry.codeDisjoint _ (pc ▸ site_inside entry j) (here ▸ child_inside entry)).elim
    | copy j candidate' here' jump' native' rest =>
      obtain ⟨same, events⟩ := child_unique native native'
      cases same
      obtain ⟨out, trace⟩ := ih first rest second
      exact ⟨out, by rw [events, trace]⟩

theorem completed_unique {s t u : State} (entry : Entry s) {left right : List Event}
    (one : Completed s t left) (two : Completed s u right) : t = u ∧ left = right :=
  replay_unique entry one.1 one.2.1 two.1 two.2.1

end Discv5.EntrySet.ARM64
