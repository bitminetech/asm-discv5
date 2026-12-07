import Proofs.Discv5CandidateFindX86_64Boundary

namespace Discv5.CandidateFind.X86_64

open X86 Discv5.Baseline Discv5.Reference.CandidateFind
open Discv5.Bucket.X86_64 (spillAddress offset_in)

set_option maxRecDepth 5000

theorem caller_span {a : Authority} {s : Cpu} (entry : Entry a s) (i : Site) :
    span (callerCode s) (sitePC s.rip i) (instructionAt i).len := by
  intro j hj
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have extents : ∀ k : Site, offsets[k.val]! + (instructionAt k).len ≤ Image.x86_64Bytes.length := by decide +kernel
  exact offset_in entry.callerCodeValid (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (extents i))

theorem caller_grant {a : Authority} {s : Cpu} (entry : Entry a s) (i : Site) (r w : Option (Address × Nat))
    (read : ∀ p n, r = some (p, n) →
      (span (stack s) p n ∨ span (returnSlot s) p n ∨ span (tableLoan s) p n ∨ span (needleLoan s) p n) ∧
      ∀ j < n, a.read (p + BitVec.ofNat 64 j) ∧ canonical (p + BitVec.ofNat 64 j) = true)
    (write : ∀ p n, w = some (p, n) → span (stack s) p n ∧
      ∀ j < n, a.write (p + BitVec.ofNat 64 j) ∧ canonical (p + BitVec.ofNat 64 j) = true) :
    Granted a s ⟨sitePC s.rip i, (instructionAt i).len, r, w⟩ :=
  ⟨.inl (caller_span entry i), fun _ h => entry.callerExecutable _ (caller_span entry i _ h), read, write⟩

theorem plain_grant {a : Authority} {s : Cpu} (entry : Entry a s) (i : Site) :
    Granted a s (event s.rip i) :=
  caller_grant entry i none none (by simp) (by simp)

theorem stack_read {a : Authority} {s : Cpu} (entry : Entry a s) {n : Nat} (positive : 0 < n) (fit : n ≤ 8) :
    span (stack s) (spillAddress s n) 8 ∧ ∀ j < 8, a.read (spillAddress s n + BitVec.ofNat 64 j) ∧
      canonical (spillAddress s n + BitVec.ofNat 64 j) = true :=
  ⟨fun _ h => slot_inside entry positive fit h, fun _ h => entry.stackReadable _ (slot_inside entry positive fit h)⟩

theorem stack_write {a : Authority} {s : Cpu} (entry : Entry a s) {n : Nat} (positive : 0 < n) (fit : n ≤ 8) :
    span (stack s) (spillAddress s n) 8 ∧ ∀ j < 8, a.write (spillAddress s n + BitVec.ofNat 64 j) ∧
      canonical (spillAddress s n + BitVec.ofNat 64 j) = true :=
  ⟨fun _ h => slot_inside entry positive fit h, fun _ h =>
    ⟨entry.stackWritable _ (slot_inside entry positive fit h), (entry.stackReadable _ (slot_inside entry positive fit h)).2⟩⟩

theorem prologue_grant {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (fit : n ≤ 6) :
    ∀ e ∈ prologueTrace s n, Granted a s e := by
  induction n with
  | zero => simp [prologueTrace]
  | succ n ih =>
    intro e found
    simp only [prologueTrace, List.mem_append, List.mem_singleton] at found
    rcases found with earlier | rfl
    · exact ih (by omega) _ earlier
    · let i : Site := ⟨n, by omega⟩
      have len : (instructionAt i).len = if n < 2 then 1 else 2 := by
        have small : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases small with eq | eq | eq | eq | eq | eq <;> simp [i, instructionAt, eq] <;> rfl
      have grant := caller_grant entry i none (some (spillAddress s (n + 1), 8)) (by simp) (by
        intro p w h
        cases h
        exact stack_write entry (by omega) (by omega))
      simpa only [prologueEvent, sitePC, i, len] using grant

theorem prepare_grant {a : Authority} {s : Cpu} (entry : Entry a s) : ∀ e ∈ prepareTrace s, Granted a s e := by
  intro e found
  rcases List.mem_append.mp found with early | later
  · exact prologue_grant entry 6 (by decide) e early
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at later
    rcases later with rfl | rfl | rfl | rfl
    all_goals apply plain_grant entry

theorem guard_grant {a : Authority} {s : Cpu} (entry : Entry a s) : ∀ e ∈ guardTrace s, Granted a s e := by
  intro e found
  simp only [guardTrace, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl
  · exact caller_grant entry 10 (some (countAddress s, 8)) none (by
      intro p w h
      cases h
      exact ⟨.inr (.inr (.inl (count_span entry))), fun j hj => entry.tableReadable _ (count_span entry j hj)⟩)
      (by simp)
  · exact plain_grant entry 11

theorem read_width {s : Cpu} {i : Nat} (d : DataRead)
    (member : d ∈ Discv5.Model.ByteEqual.X86_64.expectedReads
      (slotAddress (lookup s) i) (needle s) (spillAddress s 8) 32) :
    d = .returnWord (spillAddress s 8) ∨
      ∃ j < 32, d = .inputByte (slotAddress (lookup s) i + BitVec.ofNat 64 j) ∨
        d = .inputByte (needle s + BitVec.ofNat 64 j) := by
  unfold Discv5.Model.ByteEqual.X86_64.expectedReads at member
  rcases List.mem_append.mp member with input | ret
  · obtain ⟨k, listed, found⟩ := List.mem_flatMap.mp input
    exact .inr ⟨k, List.mem_range.mp listed, by simpa using found⟩
  · exact .inl (List.mem_singleton.mp ret)

theorem blend_event {base : Address} {sites : List CalleeSite} {reads : List DataRead} {e : Access}
    (found : e ∈ blend base sites reads) :
    ∃ i ∈ sites, e.pc = Discv5.Model.ByteEqual.X86_64.sitePC base i ∧
      e.length = (Discv5.Model.ByteEqual.X86_64.instructionAt i).len ∧ e.write = none ∧
      (e.read = none ∨ ∃ d ∈ reads, e.read = some (readAddress d)) := by
  induction sites generalizing reads e with
  | nil => simp [blend] at found
  | cons i rest ih =>
    unfold blend at found
    split at found
    · rcases List.mem_cons.mp found with rfl | later
      · refine ⟨i, by simp, rfl, rfl, rfl, ?_⟩
        cases reads with
        | nil => exact .inl rfl
        | cons d tail => exact .inr ⟨d, by simp, rfl⟩
      · obtain ⟨k, visited, pc, length, write, read⟩ := ih later
        exact ⟨k, List.mem_cons_of_mem _ visited, pc, length, write,
          read.imp_right (fun ⟨d, h, addr⟩ => ⟨d, List.mem_of_mem_tail h, addr⟩)⟩
    · rcases List.mem_cons.mp found with rfl | later
      · exact ⟨i, by simp, rfl, rfl, rfl, .inl rfl⟩
      · obtain ⟨k, visited, pc, length, write, read⟩ := ih later
        exact ⟨k, List.mem_cons_of_mem _ visited, pc, length, write, read⟩

theorem compare_grant {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat}
    (listed : i < capacity) : ∀ e ∈ compareEvents s.rip (slotAddress (lookup s) i) (needle s) (spillAddress s 8),
    Granted a s e := by
  intro e h
  obtain ⟨site, _, pc, length, write, read⟩ := blend_event h
  have code : span (calleeCode s) e.pc e.length := by
    intro j hj
    rw [pc, Discv5.Model.ByteEqual.X86_64.sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fits : ∀ k : CalleeSite, Discv5.Model.ByteEqual.X86_64.offsets[k.val]! +
        (Discv5.Model.ByteEqual.X86_64.instructionAt k).len ≤
          Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
    rw [length] at hj
    exact offset_in entry.calleeCodeValid (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (fits site))
  refine ⟨.inr code, fun _ hj => entry.calleeExecutable _ (code _ hj), ?_, by simp [write]⟩
  intro p n got
  rcases read with no | ⟨d, present, decoded⟩
  · simp [no] at got
  have pair := Option.some.inj (got.symm.trans decoded)
  have addr := congrArg Prod.fst pair
  have size := congrArg Prod.snd pair
  change p = (readAddress d).1 at addr
  change n = (readAddress d).2 at size
  rw [addr, size]
  rcases read_width d present with ret | ⟨j, hj, left | right⟩
  · cases ret
    have grant := stack_read entry (by decide : 0 < 8) (by decide : 8 ≤ 8)
    exact ⟨.inl grant.1, grant.2⟩
  · cases left
    have bytes : span (tableLoan s) (slotAddress (lookup s) i + BitVec.ofNat 64 j) 1 := by
      intro k hk
      have : k = 0 := by omega
      subst k
      simpa using id_span entry listed j hj
    exact ⟨.inr (.inr (.inl bytes)), fun k hk => entry.tableReadable _ (bytes k hk)⟩
  · cases right
    have bytes : span (needleLoan s) (needle s + BitVec.ofNat 64 j) 1 := by
      intro k hk
      have : k = 0 := by omega
      subst k
      simpa using offset_in entry.needleValid hj
    exact ⟨.inr (.inr (.inr bytes)), fun k hk => entry.needleReadable _ (bytes k hk)⟩

theorem probe_grant {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat} (listed : i < capacity) :
    ∀ e ∈ probeTrace s i, Granted a s e := by
  intro e found
  unfold probeTrace at found
  rcases List.mem_append.mp found with head | control
  · rcases List.mem_append.mp head with first | last
    · rcases List.mem_append.mp first with localSites | child
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at localSites
        rcases localSites with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact plain_grant entry _ | skip
        exact caller_grant entry 17 none (some (spillAddress s 8, 8)) (by simp) (by
          intro p w h
          cases h
          exact stack_write entry (by decide) (by decide))
      · exact compare_grant entry listed e child
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
      rcases last with rfl | rfl <;> apply plain_grant entry
  · split at control <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at control
    all_goals rcases control with rfl | rfl <;> apply plain_grant entry

theorem scan_grant {a : Authority} {s : Cpu} (entry : Entry a s) (i n : Nat) (limited : i + n ≤ count s) :
    ∀ e ∈ scanTrace s i n, Granted a s e := by
  induction n generalizing i with
  | zero =>
    intro e found
    rcases List.mem_append.mp found with left | right
    · exact guard_grant entry e left
    · cases List.mem_singleton.mp right
      exact plain_grant entry 24
  | succ n ih =>
    intro e found
    unfold scanTrace at found
    rcases List.mem_append.mp found with left | later
    · rcases List.mem_append.mp left with early | probe
      · exact guard_grant entry e early
      · exact probe_grant entry (Nat.lt_of_lt_of_le (by omega) entry.countLimit) e probe
    · split at later
      · simp at later
      · exact ih _ (by omega) e later

theorem pops_grant {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (fit : n ≤ 6) :
    ∀ e ∈ popTrace s n, Granted a s e := by
  induction n with
  | zero => simp [popTrace]
  | succ n ih =>
    intro e found
    simp only [popTrace, List.mem_append, List.mem_singleton] at found
    rcases found with early | rfl
    · exact ih (by omega) e early
    · have len : (instructionAt (popSite n)).len = if n < 4 then 2 else 1 := by
        have small : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases small with eq | eq | eq | eq | eq | eq <;> simp [popSite, instructionAt, eq] <;> rfl
      have grant := caller_grant entry (popSite n) (some (spillAddress s (6 - n), 8)) none (by
        intro p w h
        cases h
        have loan := stack_read entry (by omega : 0 < 6 - n) (by omega : 6 - n ≤ 8)
        exact ⟨.inl loan.1, loan.2⟩) (by simp)
      simpa only [popEvent, len] using grant

theorem finish_grant {a : Authority} {s : Cpu} (entry : Entry a s) : ∀ e ∈ finishTrace s, Granted a s e := by
  intro e found
  simp only [finishTrace, List.mem_append, List.mem_singleton] at found
  rcases found with (rfl | early) | rfl
  · exact plain_grant entry 25
  · exact pops_grant entry 6 (by decide) e early
  · exact caller_grant entry 32 (some (s.regs.rsp, 8)) none (by
      intro p w h
      cases h
      have loan : span (returnSlot s) s.regs.rsp 8 := fun j hj => offset_in entry.returnSlotValid hj
      exact ⟨.inr (.inl loan), fun j hj => entry.returnReadable _ (loan j hj)⟩) (by simp)

theorem whole_grant {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∀ e ∈ wholeTrace s, Granted a s e := by
  intro e found
  simp only [wholeTrace, List.mem_append] at found
  rcases found with (head | middle) | tail
  · exact prepare_grant entry e head
  · exact scan_grant entry 0 (count s) (by omega) e middle
  · exact finish_grant entry e tail

end Discv5.CandidateFind.X86_64
