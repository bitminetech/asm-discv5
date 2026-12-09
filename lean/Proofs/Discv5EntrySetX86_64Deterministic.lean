import Proofs.Discv5EntrySetX86_64InsertFinish

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

private theorem child_inside {g : Grants} {s : Cpu} (entry : Entry g s) :
    (copyCode s).Contains (copyTarget s.rip) := by
  have hit := offset_in (entry.textValid (copyCode s) (by simp [codeRegions])) (by change 0 < 9; decide)
  simpa only [BitVec.add_zero] using hit

private theorem site_injective {base : Address} {i j : Site} (same : sitePC base i = sitePC base j) : i = j := by
  have difference := congrArg (fun a : Address => a-base) same
  simp only [sitePC,BitVec.add_comm base,BitVec.add_sub_cancel] at difference
  have distinct : ∀ i j : Site, BitVec.ofNat 64 offsets[i.val]! = BitVec.ofNat 64 offsets[j.val]! → i = j := by
    decide +kernel
  exact distinct i j difference

theorem replay_unique {g : Grants} {initial s t u : Cpu} (entry : Entry g initial) {left right : List Event}
    (one : Replay initial.rip (continuation initial) s left t) (first : t.rip = continuation initial)
    (two : Replay initial.rip (continuation initial) s right u) (second : u.rip = continuation initial) :
    t = u ∧ left = right := by
  have away : copyTarget initial.rip ≠ continuation initial := fun eq =>
    entry.returnOutside (copyCode initial) (by simp [codeRegions]) (eq ▸ child_inside entry)
  induction one generalizing u right with
  | done =>
    cases two with
    | done => exact ⟨rfl,rfl⟩
    | next _ _ internal _ _ _ => exact (internal first).elim
    | copy _ _ here _ _ _ => exact (away (here.symm.trans first)).elim
  | next i live internal pc fetch _ ih =>
    cases two with
    | done => exact (internal second).elim
    | next j _ _ pc' _ rest =>
      have same := site_injective (pc.symm.trans pc')
      subst j
      obtain ⟨state,trace⟩ := ih first rest second
      exact ⟨state,congrArg (List.cons _) trace⟩
    | copy j candidate here _ _ _ =>
      exact (entry.textSeparate _ (pc ▸ site_inside entry i) (here ▸ child_inside entry)).elim
  | copy i candidate here jump native _ ih =>
    cases two with
    | done => exact (away (here.symm.trans second)).elim
    | next j _ _ pc _ _ =>
      exact (entry.textSeparate _ (pc ▸ site_inside entry j) (here ▸ child_inside entry)).elim
    | copy j candidate' here' jump' native' rest =>
      obtain ⟨same,events⟩ := Discv5.Copy.X86_64.Retires.unique native.1 native'.1 native.2 native'.2
      cases same
      obtain ⟨out,trace⟩ := ih first rest second
      exact ⟨out,by rw [events,trace]⟩

theorem completed_unique {g : Grants} {s t u : Cpu} (entry : Entry g s) {left right : List Event}
    (one : Completed s t left) (two : Completed s u right) : t = u ∧ left = right :=
  replay_unique entry one.1 one.2.1 two.1 two.2.1

end Discv5.EntrySet.X86_64
