import Proofs.Discv5OwnedKeyARM64Scan
import Proofs.Discv5OwnedKeyARM64Restore
import Requirements.Discv5OwnedKeyARM64

namespace Discv5.OwnedKey.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in setupTrace saveTrace read_from_byte_grants)
open Discv5.Copy.ARM64 (writeBytes_allPerm)

theorem caller_fetch_grant {s : State} (entry : Entry s) (site : Site) :
    s.mem.canExec (sitePC s.pc site) 4 = true ∧
      ∀ i < 4, (callerCode s).Contains (sitePC s.pc site + BitVec.ofNat 64 i) := by
  refine ⟨(entry.callerImage site).2.1, ?_⟩
  intro i hi
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply offset_in entry.callerValid
  change 4 * site.val + i < 128
  have bound := site.isLt
  omega

theorem plain_granted {s : State} (entry : Entry s) (site : Site) :
    Granted s ⟨sitePC s.pc site, none, none⟩ :=
  ⟨(caller_fetch_grant entry site).1, fun i hi => Or.inl ((caller_fetch_grant entry site).2 i hi),
    by simp, by simp⟩

theorem stack_write_granted {s : State} (entry : Entry s) (site : Site)
    (off : Nat) (fits : off + 16 ≤ 96) :
    Granted s ⟨sitePC s.pc site, none, some ((stack s).base + BitVec.ofNat 64 off, 16)⟩ := by
  refine ⟨(caller_fetch_grant entry site).1, fun i hi => Or.inl ((caller_fetch_grant entry site).2 i hi),
    by simp, ?_⟩
  intro p width equal
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal.symm)
  refine ⟨stack_grant entry [] off 16 fits, fun i hi => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (stack_valid entry) (by change off + i < 96; omega)

theorem stack_read_granted {s : State} (entry : Entry s) (site : Site)
    (off : Nat) (fits : off + 16 ≤ 96) :
    Granted s ⟨sitePC s.pc site, some ((stack s).base + BitVec.ofNat 64 off, 16), none⟩ := by
  refine ⟨(caller_fetch_grant entry site).1, fun i hi => Or.inl ((caller_fetch_grant entry site).2 i hi),
    ?_, by simp⟩
  intro p width equal
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal.symm)
  refine ⟨read_from_byte_grants _ _ _ ?_, fun i hi => Or.inr (Or.inr (Or.inr ?_))⟩
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.stackRead (off + i) (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (stack_valid entry) (by change off + i < 96; omega)

theorem save_granted {s : State} (entry : Entry s) (n : Nat) (fit : n ≤ 5) :
    ∀ e ∈ saveTrace s n, Granted s e := by
  induction n with
  | zero => simp [saveTrace]
  | succ n ih =>
    intro e seen
    rw [saveTrace, List.mem_append] at seen
    rcases seen with earlier | last
    · exact ih (by omega) e earlier
    · have site : n + 2 < 32 := by omega
      have lastGrant := stack_write_granted entry ⟨n + 2, site⟩ (16 * (n + 1)) (by omega)
      rw [List.mem_singleton] at last
      subst e
      exact lastGrant

theorem prepare_granted {s : State} (entry : Entry s) :
    ∀ e ∈ prepareTrace s, Granted s e := by
  intro e seen
  rw [prepareTrace, setupTrace, List.mem_append, List.mem_append] at seen
  rcases seen with (first | saves) | args
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl
    · have grant := stack_write_granted entry 0 0 (by decide)
      change Granted s ⟨s.pc + 0#64, none, some ((stack s).base + 0#64, 16)⟩ at grant
      simpa only [BitVec.add_zero] using grant
    · exact plain_granted entry 1
  · exact save_granted entry 5 (by decide) _ saves
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at args
    rcases args with rfl | rfl | rfl | rfl
    · exact plain_granted entry 7
    · exact plain_granted entry 8
    · exact plain_granted entry 9
    · exact plain_granted entry 10

theorem restore_granted {s : State} (entry : Entry s) (n : Nat) (fits : n ≤ 5) :
    ∀ e ∈ restoreTrace s n, Granted s e := by
  induction n with
  | zero => simp [restoreTrace]
  | succ n ih =>
    intro e seen
    rw [restoreTrace, List.mem_append] at seen
    rcases seen with earlier | later
    · exact ih (by omega) e earlier
    · rw [List.mem_singleton] at later
      subst e
      unfold restoreEvent Discv5.Bucket.ARM64.slot
      rw [show 8 * (2 * (5 - n)) = 16 * (5 - n) by omega]
      exact stack_read_granted entry (restoreSite n) (16 * (5 - n)) (by omega)

theorem finish_granted {s : State} (entry : Entry s) :
    ∀ e ∈ finishTrace s, Granted s e := by
  intro e seen
  rw [finishTrace, List.mem_append] at seen
  rcases seen with earlier | later
  · exact restore_granted entry 5 (by decide) e earlier
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at later
    rcases later with rfl | rfl
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        stack_read_granted entry 30 0 (by decide)
    · exact plain_granted entry 31

private theorem metadata_granted {s : State} (entry : Entry s) (i : Candidate) (off : Nat) (within : off < 2)
    (site : Site) :
    Granted s ⟨sitePC s.pc site, some (rowAddress s i.val + BitVec.ofNat 64 off, 1), none⟩ := by
  have index : 2 * i.val + off < (metadata s).size := by
    change 2 * i.val + off < 12
    have bound := i.isLt
    omega
  have address : rowAddress s i.val + BitVec.ofNat 64 off = (metadata s).base + BitVec.ofNat 64 (2 * i.val + off) := by
    unfold rowAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨(caller_fetch_grant entry site).1, fun j hj => .inl ((caller_fetch_grant entry site).2 j hj), ?_, by simp⟩
  intro p width eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
  rw [address]
  refine ⟨entry.metadataRead _ index, fun j hj => .inr (.inl ?_)⟩
  have z : j = 0 := by omega
  simpa only [z, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    offset_in (metadata_valid entry) index

private def fetchOffsets (n : Nat) : List Nat :=
  [0] ++ (List.replicate n [4, 8, 12, 16, 20, 24, 28]).flatten ++ [4, 32, 36, 40]

private theorem child_pc (base a b : Address) (i : Candidate) {e : Discv5.Model.ByteEqual.ARM64.Observation}
    (member : e ∈ Discv5.Model.ByteEqual.ARM64.callTrace base a b (count i)) :
    ∃ off < 44, off % 4 = 0 ∧ e.1 = base + BitVec.ofNat 64 off := by
  have countCases : count i = 2 ∨ count i = 3 ∨ count i = 4 ∨ count i = 9 := by
    simpa using table_lengths i
  have shape : (Discv5.Model.ByteEqual.ARM64.callTrace base a b (count i)).map Prod.fst =
      (fetchOffsets (count i)).map (fun off => base + BitVec.ofNat 64 off) := by
    rcases countCases with h | h | h | h
    all_goals
      rw [h]
      simp only [Discv5.Model.ByteEqual.ARM64.callTrace, fetchOffsets, List.cons_append,
        List.nil_append, List.map_cons, BitVec.add_zero]
      rfl
  have present : e.1 ∈ (Discv5.Model.ByteEqual.ARM64.callTrace base a b (count i)).map Prod.fst :=
    List.mem_map.mpr ⟨e, member, rfl⟩
  rw [shape] at present
  obtain ⟨off, listed, eq⟩ := List.mem_map.mp present
  have limits : ∀ j : Candidate, ∀ n ∈ fetchOffsets (count j), n < 44 ∧ n % 4 = 0 := by
    decide +kernel
  exact ⟨off, (limits i off listed).1, (limits i off listed).2, eq.symm⟩

private theorem compare_granted {s : State} (entry : Entry s) (i : Candidate)
    (length : keyLength s = BitVec.ofNat 64 (count i)) {e : Access}
    (seen : e ∈ compareEvents s.pc (key s) (nameAddress s i) (count i)) : Granted s e := by
  obtain ⟨ev, inside, rfl⟩ := List.mem_map.mp seen
  obtain ⟨off, last, aligned, pc⟩ := child_pc _ _ _ i inside
  have fits : 4 * (off / 4) = off := by omega
  have executable := (entry.calleeImage (off / 4) (by change off / 4 < 11; omega)).2.1
  rw [fits, ← pc] at executable
  refine ⟨executable, ?_, ?_, by simp⟩
  · intro j hj
    change (callerCode s).Contains (ev.1 + BitVec.ofNat 64 j) ∨
      (calleeCode s).Contains (ev.1 + BitVec.ofNat 64 j)
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .inr (offset_in (callee_valid entry) (by change off + j < 44; omega))
  · intro a w signature
    have observed : ev.2.map (fun a => (a, 1)) = some (a, w) := signature
    obtain ⟨address, addrEq, eq⟩ := Option.map_eq_some_iff.mp observed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have hits := List.mem_filterMap.mpr ⟨ev, inside, addrEq⟩
    obtain ⟨j, hj, left | right⟩ :=
      (Discv5.Model.ByteEqual.ARM64.callTrace_read_footprint (target s.pc) (key s) (nameAddress s i) address (count i)).mp hits
    · subst address
      have jFits : j < (input s).size := input_size length ▸ hj
      refine ⟨entry.inputRead j jFits, fun k hk => .inl ?_⟩
      have z : k = 0 := by omega
      simpa only [z, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        offset_in entry.inputValid jFits
    · subst address
      have span := table_bounds i
      have jFits : start i + j < (names s).size := by change start i + j < Image.names.length; omega
      have rightAddr : nameAddress s i + BitVec.ofNat 64 j =
          (names s).base + BitVec.ofNat 64 (start i + j) := by
        unfold nameAddress
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [rightAddr]
      refine ⟨entry.namesRead _ jFits, fun k hk => .inr (.inr (.inl ?_))⟩
      have z : k = 0 := by omega
      simpa only [z, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        offset_in (names_valid entry) jFits

theorem probe_granted {s : State} (entry : Entry s) (i : Candidate) {e : Access}
    (seen : e ∈ probeTrace s i) : Granted s e := by
  unfold probeTrace at seen
  rcases List.mem_append.mp seen with before | after
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at before
    rcases before with rfl | rfl | rfl
    · exact metadata_granted entry i 1 (by decide) 11
    · exact plain_granted entry 12
    · exact plain_granted entry 13
  · split at after
    next present =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at after
      rcases after with ((rfl | rfl | rfl | rfl | rfl | rfl) | compared) | rfl
      · have grant := metadata_granted entry i 0 (by decide) 14
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using grant
      · exact plain_granted entry 15
      · exact plain_granted entry 16
      · exact plain_granted entry 17
      · exact plain_granted entry 18
      · exact plain_granted entry 19
      · exact compare_granted entry i (beq_iff_eq.mp present) compared
      · exact plain_granted entry 20
    next _ => exact (List.not_mem_nil after).elim

theorem scan_granted {s : State} (entry : Entry s) (n index : Nat) {e : Access}
    (seen : e ∈ scanTrace s index n) : Granted s e := by
  induction n generalizing index with
  | zero =>
    obtain rfl := List.mem_singleton.mp seen
    exact plain_granted entry 24
  | succ n ih =>
    unfold scanTrace at seen
    rcases List.mem_append.mp seen with probe | after
    · exact probe_granted entry _ probe
    · split at after
      · exact (List.not_mem_nil after).elim
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at after
        rcases after with (rfl | rfl | rfl) | next
        · exact plain_granted entry 21
        · exact plain_granted entry 22
        · exact plain_granted entry 23
        · exact ih _ next

end Discv5.OwnedKey.ARM64
