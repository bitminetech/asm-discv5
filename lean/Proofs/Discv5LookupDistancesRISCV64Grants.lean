import Proofs.Discv5LookupDistancesRISCV64Run

namespace Discv5.LookupDistances.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding granulesAt)
open Discv5.Bucket.RISCV64 (Placement slotAddress)

private theorem fetch_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {site : Site} (member : site ∈ sites) (fetch : Address × Nat)
    (fromSite : fetch ∈ granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding) (i : Nat) (fit : i < fetch.2) :
    let addr := fetch.1 + BitVec.ofNat 64 i
    (callerCode base).Contains addr ∧ p.executable addr := by
  dsimp only
  have bounds := (geometry member).2.2
  let pc := base + BitVec.ofNat 64 site.offset
  have ordinary : ∀ j < 4, (callerCode base).Contains (pc + BitVec.ofNat 64 j) := body_span entry.callerValid bounds
  have owns : (callerCode base).Contains (fetch.1 + BitVec.ofNat 64 i) := by
    change fetch ∈ granulesAt pc site.encoding at fromSite
    unfold granulesAt at fromSite
    split at fromSite
    · simp only [List.mem_singleton] at fromSite
      subst fetch
      exact ordinary i fit
    · cases h : site.encoding <;> rw [h] at fromSite
      · simp only [List.mem_singleton] at fromSite
        subst fetch
        exact ordinary i (by change i < 2 at fit; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at fromSite
        rcases fromSite with rfl | rfl
        · exact ordinary i (by change i < 2 at fit; omega)
        · rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
          exact ordinary (2 + i) (by change i < 2 at fit; omega)
  exact ⟨owns, entry.platform.execGrant _ (.inl owns)⟩

private theorem observation_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {site : Site} (member : site ∈ sites) (address : Address)
    (read : ∀ a n, (observe 0 site address).read = some (a, n) → n = 8 ∧ Span (stack s) a n)
    (write : ∀ a n, (observe 0 site address).write = some (a, n) → n = 8 ∧ Span (stack s) a n) :
    BodyGranted p base s (observe (base + BitVec.ofNat 64 site.offset) site address) := by
  refine ⟨site_within entry member, fetch_granted entry member, ?_, ?_⟩
  · intro a n h
    obtain ⟨width, span⟩ := read a n h
    exact ⟨width, span, fun i hi => entry.platform.readGrant _ (.inr (span i hi))⟩
  · intro a n h
    obtain ⟨width, span⟩ := write a n h
    exact ⟨width, span, fun i hi => entry.platform.writeGrant _ (span i hi)⟩

private theorem static_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (index : Fin 55) (read : (observe 0 (siteAt index) 0).read = none)
    (write : (observe 0 (siteAt index) 0).write = none) :
    BodyGranted p base s (observe (base + BitVec.ofNat 64 (siteAt index).offset) (siteAt index) 0) := by
  apply observation_granted entry (site_mem index)
  · intro a n h
    rw [read] at h
    contradiction
  · intro a n h
    rw [write] at h
    contradiction

private theorem spill_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n : Nat) (bound : n ≤ 13) : ∀ event ∈ spillTrace s base n, BodyGranted p base s event := by
  induction n with
  | zero => simp [spillTrace]
  | succ n ih =>
    intro event member
    have fit : n < 13 := by omega
    rw [spillTrace, dif_pos fit, List.mem_append, List.mem_singleton] at member
    rcases member with earlier | rfl
    · exact ih (by omega) _ earlier
    · let j : Fin 55 := ⟨n + 1, by omega⟩
      obtain ⟨offset, _, op⟩ := spill_opcode n fit j rfl
      change BodyGranted p base s (observe (base + BitVec.ofNat 64 (2 + 2 * n)) (siteAt j) (slotAddress s n))
      rw [← offset]
      apply observation_granted entry (site_mem j)
      · intro a width h
        simp [observe, Discv5.Bucket.RISCV64.observe, op] at h
      · intro a width h
        simp only [observe, Discv5.Bucket.RISCV64.observe, op, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, (spill_slot entry n fit).1⟩

theorem entry_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∀ event ∈ entryTrace s base, BodyGranted p base s event := by
  intro e h
  simp only [entryTrace, List.mem_append, invokeTrace, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with (rfl | h) | rfl
  · have check := static_granted entry 0 rfl rfl
    change BodyGranted p base s (observe (base + 0#64) (siteAt 0) 0) at check
    simpa only [BitVec.add_zero] using check
  · exact spill_granted entry 13 (by decide) e h
  · exact static_granted entry 14 rfl rfl

private theorem scalar_path_range {s t : ScalarState} {fuel : Nat} {path : List (Fin 55)}
    (run : scalarRun fuel s = some (t, path)) :
    ∀ i ∈ path, 15 ≤ i.val ∧ i.val < 40 := by
  induction fuel generalizing s t path with
  | zero => simp [scalarRun] at run
  | succ fuel recur =>
    simp only [scalarRun] at run
    by_cases stop : s.pc = 108
    · rw [if_pos stop] at run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj run)
      simp
    · rw [if_neg stop] at run
      cases hit : scalarAt s.pc with
      | none => simp [hit] at run
      | some choice =>
        obtain ⟨index, next, inst⟩ := choice
        cases moved : inst.apply s next with
        | none => simp [hit, moved] at run
        | some state =>
          cases tail : scalarRun fuel state with
          | none => simp [hit, moved, tail] at run
          | some computed =>
            obtain ⟨finish, events⟩ := computed
            simp [hit, moved, tail] at run
            obtain ⟨_, rfl⟩ := run
            intro i mem
            rcases List.mem_cons.mp mem with rfl | later
            · have allGood : scalarSites.all
                  (fun item => decide (15 ≤ item.1.val ∧ item.1.val < 40)) = true := by decide +kernel
              exact of_decide_eq_true (List.all_eq_true.mp allGood _ (List.mem_of_find?_eq_some hit))
            · exact recur tail i later

theorem scalar_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {small : ScalarState} {path : List (Fin 55)} {fuel : Nat}
    (knownRun : (scalarRun fuel small).map Prod.snd = some path) :
    ∀ e ∈ path.map (scalarEvent base), BodyGranted p base s e := by
  cases found : scalarRun fuel small with
  | none => simp [found] at knownRun
  | some computed =>
    obtain ⟨state, visited⟩ := computed
    have eq : visited = path := by simpa only [found, Option.map_some, Option.some.injEq] using knownRun
    subst path
    intro e event
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp event
    have inside := scalar_path_range found i member
    have allPlain : ∀ i : Fin 55, 15 ≤ i.val → i.val < 40 →
        (observe 0 (siteAt i) 0).read = none ∧ (observe 0 (siteAt i) 0).write = none := by decide +kernel
    obtain ⟨read, write⟩ := allPlain i inside.1 inside.2
    exact static_granted entry i read write

theorem exit_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∀ event ∈ exitTrace s base, BodyGranted p base s event := by
  intro e h
  simp only [exitTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | (rfl | rfl)
  · unfold restoreTrace at h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    let j : Fin 55 := ⟨40 + i, by have := i.isLt; omega⟩
    obtain ⟨offset, _, op⟩ := restore_opcode i i.isLt j rfl
    change BodyGranted p base s (observe (base + BitVec.ofNat 64 (108 + 2 * i)) (siteAt j) (slotAddress s i))
    rw [← offset]
    apply observation_granted entry (site_mem j)
    · intro a width h
      simp only [observe, Discv5.Bucket.RISCV64.observe, op, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, (spill_slot entry i i.isLt).1⟩
    · intro a width h
      simp [observe, Discv5.Bucket.RISCV64.observe, op] at h
  · exact static_granted entry 53 rfl rfl
  · exact static_granted entry 54 rfl rfl

theorem child_granted (logProof : Discv5.LogDistance.RISCV64.EqualStatement)
    {p : Placement} {s t : Machine} {base : Address} {trace : List Discv5.LogDistance.RISCV64.Access}
    (entry : Entry p s base) (run : Discv5.LogDistance.RISCV64.Completed (target base) (entered p s base) t trace) :
    ∀ e ∈ trace, CalleeGranted p base s e := by
  intro e h
  have permissions := (logProof.memorySafety _ _ _ _ _ (callee_entry entry) run).1 e h
  obtain ⟨pc, fetch, read⟩ := permissions
  refine ⟨pc, fetch, ?_⟩
  intro addr isRead
  obtain ⟨owned, readable⟩ := read addr isRead
  rw [entered_view_left p s base, entered_view_right p s base] at owned
  exact ⟨owned, readable⟩

end Discv5.LookupDistances.RISCV64
