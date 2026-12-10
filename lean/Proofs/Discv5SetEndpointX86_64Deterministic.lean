import Proofs.Discv5SetEndpointX86_64RawExecution
import Proofs.Discv5StoreBEX86_64Contract

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

private theorem entry_inside {g : Grants} {s : Cpu} (entry : Entry g s) :
    (entryCode s).Contains (entrySetTarget s.rip) := by
  have hit := Discv5.Bucket.X86_64.offset_in (entry.textValid (entryCode s) (by simp [codeRegions])) (by change 0 < 285; decide)
  simpa only [BitVec.add_zero] using hit

private theorem store_inside {g : Grants} {s : Cpu} (entry : Entry g s) :
    (storeCode s).Contains (storeBETarget s.rip) := by
  have hit := Discv5.Bucket.X86_64.offset_in (entry.textValid (storeCode s) (by simp [codeRegions])) (by change 0 < 31; decide)
  simpa only [BitVec.add_zero] using hit

private theorem site_injective {base : Address} {i j : Site} (same : sitePC base i = sitePC base j) : i = j := by
  have difference := congrArg (fun a : Address => a-base) same
  simp only [sitePC,BitVec.add_comm base,BitVec.add_sub_cancel] at difference
  have distinct : ∀ i j : Site, BitVec.ofNat 64 offsets[i.val]! = BitVec.ofNat 64 offsets[j.val]! → i = j := by
    decide +kernel
  exact distinct i j difference

private theorem child_targets_ne (base : Address) : entrySetTarget base ≠ storeBETarget base := by
  intro equal
  have impossible : (640#64) = (5696#64) := (BitVec.sub_right_inj base).mp equal
  contradiction

theorem replay_unique {g : Grants} {initial s t u : Cpu} (entry : Entry g initial) {left right : List Event}
    (one : Replay g initial.rip (continuation initial) s left t) (first : t.rip = continuation initial)
    (two : Replay g initial.rip (continuation initial) s right u) (second : u.rip = continuation initial) :
    t = u ∧ left = right := by
  have entryAway : entrySetTarget initial.rip ≠ continuation initial := fun eq =>
    entry.returnOutside (entryCode initial) (by simp [codeRegions]) (eq ▸ entry_inside entry)
  have storeAway : storeBETarget initial.rip ≠ continuation initial := fun eq =>
    entry.returnOutside (storeCode initial) (by simp [codeRegions]) (eq ▸ store_inside entry)
  induction one generalizing u right with
  | done =>
    cases two with
    | done => exact ⟨rfl,rfl⟩
    | next _ _ internal _ _ _ => exact (internal first).elim
    | entrySet _ _ here _ _ _ _ => exact (entryAway (here.symm.trans first)).elim
    | storeBE here _ _ _ _ => exact (storeAway (here.symm.trans first)).elim
  | next i live internal pc fetch _ ih =>
    cases two with
    | done => exact (internal second).elim
    | next j _ _ pc' _ rest =>
      have same := site_injective (pc.symm.trans pc')
      subst j
      obtain ⟨state,trace⟩ := ih first rest second
      exact ⟨state,congrArg (List.cons _) trace⟩
    | entrySet j candidate here _ _ _ _ =>
      exact (caller_entry_apart entry _ (pc ▸ site_inside entry i) (here ▸ entry_inside entry)).elim
    | storeBE here _ _ _ _ =>
      exact (caller_store_apart entry _ (pc ▸ site_inside entry i) (here ▸ store_inside entry)).elim
  | entrySet i candidate here jump ready native _ ih =>
    cases two with
    | done => exact (entryAway (here.symm.trans second)).elim
    | next j _ _ pc _ _ =>
      exact (caller_entry_apart entry _ (pc ▸ site_inside entry j) (here ▸ entry_inside entry)).elim
    | entrySet j candidate' here' jump' ready' native' rest =>
      obtain ⟨same,events⟩ := Discv5.EntrySet.X86_64.completed_unique ready native native'
      cases same
      obtain ⟨out,trace⟩ := ih first rest second
      exact ⟨out,by rw [events,trace]⟩
    | storeBE here' _ _ _ _ =>
      exact (child_targets_ne initial.rip (here.symm.trans here')).elim
  | storeBE here jump ready native _ ih =>
    cases two with
    | done => exact (storeAway (here.symm.trans second)).elim
    | next j _ _ pc _ _ =>
      exact (caller_store_apart entry _ (pc ▸ site_inside entry j) (here ▸ store_inside entry)).elim
    | entrySet j candidate' here' _ _ _ _ =>
      exact (child_targets_ne initial.rip (here'.symm.trans here)).elim
    | storeBE here' jump' ready' native' rest =>
      obtain ⟨same,events⟩ := Discv5.StoreBE.X86_64.retires_first_unique native.retires native'.retires
        native.returns native'.returns native.first native'.first
      cases same
      obtain ⟨out,trace⟩ := ih first rest second
      exact ⟨out,by rw [events,trace]⟩

theorem completed_unique {g : Grants} {s t u : Cpu} (entry : Entry g s) {left right : List Event}
    (one : Completed g s t left) (two : Completed g s u right) : t = u ∧ left = right :=
  replay_unique entry one.1 one.2.1 two.1 two.2.1

end Discv5.SetEndpoint.X86_64
