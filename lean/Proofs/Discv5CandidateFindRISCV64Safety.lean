import Requirements.Discv5CandidateFindRISCV64
import Proofs.Discv5CandidateFindRISCV64Run
import Proofs.Discv5CandidateFindRISCV64Deterministic

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding granulesAt)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Reference.CandidateFind hiding slotAddress

local notation "candidateAddress" => Discv5.Reference.CandidateFind.slotAddress

theorem granule_from_span {code : Region} {pc : Address} (lease : Span code pc 4)
    (access : Address × Nat) (which : access = (pc, 4) ∨ access = (pc, 2) ∨ access = (pc + 2#64, 2)) :
    Span code access.1 access.2 := by
  intro j hj
  rcases which with rfl | rfl | rfl
  · exact lease j hj
  · exact lease j (by change j < 2 at hj; omega)
  · rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
    exact lease (2 + j) (by change j < 2 at hj; omega)

theorem caller_fetch_grant {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {site : Site} (member : site ∈ sites) :
    FetchGrant p (callerCode base) (granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding) := by
  intro access found j hj
  have siteSpan := body_span entry.callerValid (geometry member).2.2
  have forms : access = (base + BitVec.ofNat 64 site.offset, 4) ∨
      access = (base + BitVec.ofNat 64 site.offset, 2) ∨
      access = (base + BitVec.ofNat 64 site.offset + 2#64, 2) := by
    unfold granulesAt at found
    split at found
    · exact .inl (List.mem_singleton.mp found)
    · cases op : site.encoding <;> rw [op] at found
      · exact .inr (.inl (List.mem_singleton.mp found))
      · exact .inr (by simpa using found)
  have within := granule_from_span siteSpan access forms j hj
  exact ⟨within, entry.platform.execGrant _ (.inl within)⟩

theorem caller_grant {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Index} (addr : Address)
    (read : ∀ a n, (observe 0 (siteAt i) addr).read = some (a, n) →
      n = 8 ∧ (Span (stack s) a n ∨ Span (tableLoan s) a n))
    (write : ∀ a n, (observe 0 (siteAt i) addr).write = some (a, n) →
      n = 8 ∧ Span (stack s) a n) :
    Granted p base s (callerEvent base i addr) := by
  refine ⟨site_within entry (site_mem i), caller_fetch_grant entry (site_mem i), ?_, ?_⟩
  · intro a n h
    obtain ⟨width, loan⟩ := read a n h
    refine ⟨width, loan, fun j hj => entry.platform.readGrant _ ?_⟩
    exact loan.elim (fun stack => .inr (stack j hj)) (fun table => .inl (.inl (table j hj)))
  · intro a n h
    obtain ⟨width, loan⟩ := write a n h
    exact ⟨width, loan, fun j hj => entry.platform.writeGrant _ (loan j hj)⟩

theorem plain_grant {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) (i : Index)
    (read : (observe 0 (siteAt i) 0).read = none) (write : (observe 0 (siteAt i) 0).write = none) :
    Granted p base s (callerEvent base i) := by
  apply caller_grant entry 0
  · intro a n h
    rw [read] at h
    contradiction
  · intro a n h
    rw [write] at h
    contradiction

theorem spill_grant {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n : Nat) (fit : n ≤ 13) : ∀ e ∈ spillTrace s base n, Granted p base s e := by
  induction n with
  | zero => simp [spillTrace]
  | succ n ih =>
    intro e found
    rw [spillTrace, dif_pos (by omega : n < 13), List.mem_append, List.mem_singleton] at found
    rcases found with early | rfl
    · exact ih (by omega) e early
    · let j : Index := ⟨n + 1, by omega⟩
      obtain ⟨offset, _, op⟩ := spill_opcode n (by omega) j rfl
      change Granted p base s (.caller (observe (base + BitVec.ofNat 64 (2 + 2 * n)) (siteAt j) (slotAddress s n)))
      rw [← offset]
      apply caller_grant (i := j) entry
      · simp [observe, op]
      · intro a width h
        simp only [observe, op, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, (spill_slot entry n (by omega)).1⟩

theorem prepare_grant {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∀ e ∈ prepareTrace s base, Granted p base s e := by
  intro e found
  simp only [prepareTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with (rfl | saved) | (rfl | rfl | rfl)
  · simpa only [allocationEvent, callerEvent, sitePC, show (siteAt 0).offset = 0 from rfl, BitVec.add_zero]
      using plain_grant entry 0 rfl rfl
  · exact spill_grant entry 13 (by decide) e saved
  · exact plain_grant entry 14 rfl rfl
  · exact plain_grant entry 15 rfl rfl
  · exact plain_grant entry 16 rfl rfl

theorem guard_grant {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∀ e ∈ guardTrace s base, Granted p base s e := by
  intro e found
  simp only [guardTrace, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl
  · apply caller_grant (i := 17) entry
    · intro a w h
      change some (countAddress s, 8) = some (a, w) at h
      cases h
      exact ⟨rfl, .inr (count_span entry)⟩
    · intro a n h
      change (none : Option (Address × Nat)) = some (a, n) at h
      contradiction
  · exact plain_grant entry 18 rfl rfl

theorem child_fetch_site {base a b : Address} {n : Nat}
    {e : Discv5.Model.ByteEqual.RISCV64.Observation}
    (found : e ∈ Discv5.Model.ByteEqual.RISCV64.callTrace base a b n) :
    ∃ site ∈ Discv5.Model.ByteEqual.RISCV64.sites,
      e.fetches = Discv5.Model.ByteEqual.RISCV64.granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding := by
  let owns := fun (e : Discv5.Model.ByteEqual.RISCV64.Observation) =>
    ∃ site ∈ Discv5.Model.ByteEqual.RISCV64.sites,
      e.fetches = Discv5.Model.ByteEqual.RISCV64.granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding
  have possible (i : Fin 12) (data : Option Address) :
      owns (Discv5.Model.ByteEqual.RISCV64.observationAt base (Discv5.Model.ByteEqual.RISCV64.siteAt i) data) :=
    ⟨_, List.getElem_mem i.isLt, rfl⟩
  have loop : ∀ n a b, ∀ e ∈ Discv5.Model.ByteEqual.RISCV64.loopTrace base a b n, owns e := by
    intro n
    induction n with
    | zero =>
      intro a b e h
      simp only [Discv5.Model.ByteEqual.RISCV64.loopTrace, Discv5.Model.ByteEqual.RISCV64.returnTrace,
        List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      all_goals exact possible _ _
    | succ n ih =>
      intro a b e h
      rcases List.mem_append.mp h with head | tail
      · simp only [Discv5.Model.ByteEqual.RISCV64.roundTrace, List.mem_cons, List.not_mem_nil, or_false] at head
        rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals exact possible _ _
      · exact ih _ _ _ tail
  rcases List.mem_cons.mp found with rfl | h
  · exact possible 0 none
  · exact loop _ _ _ _ h

theorem child_grant {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {i : Nat} (listed : i < capacity) :
    ∀ e ∈ childTrace p s base i, Granted p base s e := by
  intro e found
  obtain ⟨e, child, rfl⟩ := List.mem_map.mp found
  refine ⟨?_, ?_⟩
  · obtain ⟨site, member, fetches⟩ := child_fetch_site child
    intro access fromSite j hj
    rw [fetches] at fromSite
    have sizes := (Discv5.Model.ByteEqual.RISCV64.site_bounds member).1
    have all := address_span entry.calleeValid (off := site.offset) (width := 4) sizes
    let pc := target base + BitVec.ofNat 64 site.offset
    have forms : access = (pc, 4) ∨ access = (pc, 2) ∨ access = (pc + 2#64, 2) := by
      unfold Discv5.Model.ByteEqual.RISCV64.granulesAt at fromSite
      split at fromSite
      · exact .inl (List.mem_singleton.mp fromSite)
      · cases op : site.encoding <;> rw [op] at fromSite
        · exact .inr (.inl (List.mem_singleton.mp fromSite))
        · exact .inr (by simpa using fromSite)
    have inside := granule_from_span all access forms j hj
    exact ⟨inside, entry.platform.execGrant _ (.inr inside)⟩
  · intro a observed
    have read : a ∈ ((Discv5.Model.ByteEqual.RISCV64.callTrace (target base) (candidateAddress (lookup s) i)
        (needle s) 32).filterMap Discv5.Model.ByteEqual.RISCV64.Observation.data) :=
      List.mem_filterMap.mpr ⟨e, child, observed⟩
    rw [Discv5.Model.ByteEqual.RISCV64.callTrace_reads] at read
    obtain ⟨k, bounded, byte⟩ := List.mem_flatMap.mp read
    have fits := List.mem_range.mp bounded
    simp only [List.mem_cons, List.not_mem_nil, or_false] at byte
    have inside : InputData s a := by
      rcases byte with left | right
      · exact .inl (left.symm ▸ id_span entry listed k fits)
      · have span := address_span entry.needleValid (off := 0) (width := 32) (by decide : 0 + 32 ≤ 32) k fits
        exact .inr (right.symm ▸ (by simpa [needleLoan] using span))
    exact ⟨inside, entry.platform.readGrant _ (.inl inside)⟩

theorem probe_grant {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {i : Nat} (listed : i < capacity) :
    ∀ e ∈ probeTrace p s base i, Granted p base s e := by
  intro e found
  simp only [probeTrace, List.mem_append, List.mem_singleton] at found
  rcases found with (((setup | rfl) | child) | rfl) | after
  · simp only [probeSetupTrace, List.mem_cons, List.not_mem_nil, or_false] at setup
    rcases setup with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact plain_grant entry _ rfl rfl
  · exact plain_grant entry 26 rfl rfl
  · exact child_grant entry listed e child
  · exact plain_grant entry 27 rfl rfl
  · split at after <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at after
    all_goals rcases after with rfl | rfl <;> exact plain_grant entry _ rfl rfl

theorem scan_grant {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i n : Nat) (limited : i + n ≤ count p s) : ∀ e ∈ scanTrace p s base i n, Granted p base s e := by
  induction n generalizing i with
  | zero =>
    intro e found
    rcases List.mem_append.mp found with head | last
    · exact guard_grant entry e head
    · cases List.mem_singleton.mp last
      exact plain_grant entry 32 rfl rfl
  | succ n ih =>
    intro e found
    unfold scanTrace at found
    rcases List.mem_append.mp found with pre | later
    · rcases List.mem_append.mp pre with guard | round
      · exact guard_grant entry e guard
      · exact probe_grant entry (Nat.lt_of_lt_of_le (by omega) entry.countLimit) e round
    · split at later
      · simp at later
      · exact ih _ (by omega) e later

theorem exit_grant {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∀ e ∈ exitTrace s base, Granted p base s e := by
  intro e found
  simp only [exitTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with restored | rfl | rfl
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp restored
    let j : Index := ⟨33 + i, by have := i.isLt; omega⟩
    obtain ⟨off, _, op⟩ := restore_opcode i i.isLt j rfl
    change Granted p base s (.caller (observe (base + BitVec.ofNat 64 (80 + 2 * i)) (siteAt j) (slotAddress s i)))
    rw [← off]
    apply caller_grant (i := j) entry
    · intro a w h
      simp only [observe, op, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, .inl (spill_slot entry i i.isLt).1⟩
    · simp [observe, op]
  · exact plain_grant entry 46 rfl rfl
  · exact plain_grant entry 47 rfl rfl

theorem whole_grant {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∀ e ∈ wholeTrace p s base, Granted p base s e := by
  intro e h
  simp only [wholeTrace, List.mem_append] at h
  rcases h with (head | loop) | tail
  · exact prepare_grant entry e head
  · exact scan_grant entry 0 (count p s) (by omega) e loop
  · exact exit_grant entry e tail

end Discv5.CandidateFind.RISCV64
