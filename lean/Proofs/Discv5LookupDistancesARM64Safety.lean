import Proofs.Discv5LookupDistancesARM64Run

namespace Discv5.LookupDistances.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in setupTrace saveTrace savedBytes saved_length slot read_from_byte_grants)
open Discv5.Copy.ARM64 (writeBytes_allPerm writeBytes_readable writeBytes_perm)

private theorem site_granted {s : State} (entry : Entry s) (i : Fin 40)
    (read write : Option (Address × Nat))
    (reads : ∀ a w, read = some (a, w) → Readable s a w)
    (writes : ∀ a w, write = some (a, w) → Writable s a w) :
    Granted s ⟨s.pc + BitVec.ofNat 64 (4 * i.val), read, write⟩ := by
  refine ⟨.inl ?_, (entry.callerImage i).2.1, reads, writes⟩
  intro j hj
  change (callerCode s).Contains ((callerCode s).base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in entry.callerCodeValid (by change 4 * i.val + j < 160; have := i.isLt; omega)

private theorem scalar_granted {s : State} (entry : Entry s) (i : Fin 40) :
    Granted s ⟨s.pc + BitVec.ofNat 64 (4 * i.val), none, none⟩ :=
  site_granted entry i none none (by simp) (by simp)

private theorem slot_within {s : State} (entry : Entry s) (off : Nat) (fit : off + 16 ≤ 96) :
    ∀ j < 16, (stack s).Contains ((stack s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (stack_valid entry) (by change off + j < 96; omega)

private theorem push_granted {s : State} (entry : Entry s) (i : Fin 40) (off : Nat) (fit : off + 16 ≤ 96) :
    Granted s ⟨s.pc + BitVec.ofNat 64 (4 * i.val), none, some ((stack s).base + BitVec.ofNat 64 off, 16)⟩ := by
  apply site_granted entry i _ _ (by simp)
  intro addr width eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨stack_write entry [] off 16 fit, slot_within entry off fit⟩

private theorem pop_granted {s : State} (entry : Entry s) (i : Fin 40) (off : Nat) (fit : off + 16 ≤ 96) :
    Granted s ⟨s.pc + BitVec.ofNat 64 (4 * i.val), some ((stack s).base + BitVec.ofNat 64 off, 16), none⟩ := by
  apply site_granted entry i _ _ _ (by simp)
  intro addr width eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨read_from_byte_grants _ _ 16 ?_, .inr (.inr (slot_within entry off fit))⟩
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.stackRead (off + j) (by omega)

private theorem more_push_grants {s : State} (entry : Entry s) (n : Nat) (bound : n ≤ 5)
    {event : Access} (member : event ∈ saveTrace s n) : Granted s event := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [saveTrace, List.mem_append, List.mem_singleton] at member
    rcases member with inside | rfl
    · exact ih (by omega) inside
    · exact push_granted entry ⟨n + 2, by omega⟩ (16 * (n + 1)) (by omega)

private theorem initial_grants {s : State} (entry : Entry s) {event : Access}
    (member : event ∈ initialTrace s) : Granted s event := by
  simp only [initialTrace, setupTrace, List.cons_append, List.nil_append,
    List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | middle | rfl
  · have grant := push_granted entry 0 0 (by decide)
    change Granted s ⟨s.pc + 0#64, none, some ((stack s).base + 0#64, 16)⟩ at grant
    simpa only [BitVec.add_zero] using grant
  · exact scalar_granted entry 1
  · exact more_push_grants entry 5 (by decide) middle
  · exact scalar_granted entry 7

private theorem restore_granted {s : State} (entry : Entry s) (n : Nat) (fit : n < 5) : Granted s (restoreEvent s n) := by
  have pc : 4 * (33 + n) = 132 + 4 * n := by omega
  unfold restoreEvent slot
  rw [← pc]
  exact pop_granted entry ⟨33 + n, by omega⟩ (8 * (2 * (5 - n))) (by omega)

private theorem epilogue_grants {s : State} (entry : Entry s) {event : Access}
    (member : event ∈ restoreTrace s ++ returnTrace s) : Granted s event := by
  simp only [restoreTrace, returnTrace, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact restore_granted entry 0 (by decide)
  · exact restore_granted entry 1 (by decide)
  · exact restore_granted entry 2 (by decide)
  · exact restore_granted entry 3 (by decide)
  · exact restore_granted entry 4 (by decide)
  · have grant := pop_granted entry 38 0 (by decide)
    change Granted s ⟨s.pc + 152, some ((stack s).base + 0#64, 16), none⟩ at grant
    simpa only [BitVec.add_zero] using grant
  · exact scalar_granted entry 39

private theorem child_grant {s : State} (entry : Entry s) {e : Discv5.LogDistance.ARM64.Access}
    (granted : Discv5.LogDistance.ARM64.Granted (entered s) e) : Granted s (logAccess e) := by
  obtain ⟨code, executable, data⟩ := granted
  refine ⟨.inr code, ?_, ?_, by simp [Discv5.Bucket.ARM64.logAccess]⟩
  · change s.mem.canExec e.1 4 = true
    simpa only [entered_mem, Memory.canExec, writeBytes_allPerm] using executable
  · intro addr width observed
    obtain ⟨_, valid, footprint⟩ := data addr width observed
    change (∀ j < width, (targetId s).Contains (addr + BitVec.ofNat 64 j)) ∨
      (∀ j < width, (remoteId s).Contains (addr + BitVec.ofNat 64 j)) at footprint
    rw [entered_mem, writeBytes_readable] at valid
    · exact ⟨valid, footprint.elim Or.inl (fun loan => .inr (.inl loan))⟩
    · intro p read written
      obtain ⟨j, within, atRead⟩ := read
      obtain ⟨k, saved, atWrite⟩ := written
      have onStack : (stack s).Contains p := atWrite.symm ▸ offset_in (stack_valid entry) (by
        rw [saved_length] at saved
        exact saved)
      obtain ⟨_, _, separateLeft, separateRight⟩ := entry.stackSeparate _ onStack
      rcases footprint with left | right
      · exact separateLeft (atRead.symm ▸ left j within)
      · exact separateRight (atRead.symm ▸ right j within)

theorem grants_for_execution (callee : Discv5.LogDistance.ARM64.EqualStatement)
    {s t : State} {trace : List Access} (entry : Entry s) (execution : Execution s t trace) :
    ∀ event ∈ trace, Granted s event := by
  obtain ⟨child, log, path, ran, _, rfl⟩ := execution.decomposition
  intro event member
  simp only [fullTrace, List.append_assoc, List.mem_append] at member
  rcases member with initial | call | arithmetic | epilogue
  · exact initial_grants entry initial
  · obtain ⟨record, inLog, rfl⟩ := List.mem_map.mp call
    exact child_grant entry ((callee.memorySafety _ _ _ (callee_entry entry) ran).1 record inLog)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp arithmetic
    exact scalar_granted entry i
  · exact epilogue_grants entry (by simpa only [List.mem_append] using epilogue)

theorem final_cells {s t : State} {trace : List Access} (entry : Entry s) (execution : Execution s t trace)
    {addr : Address} (outside : ¬(stack s).Contains addr) : t.mem.cells addr = s.mem.cells addr := by
  rw [execution.memory]
  exact spill_outside entry (bytes := savedBytes s 6) (by rw [saved_length]; decide) outside

theorem final_perms {s t : State} {trace : List Access} (execution : Execution s t trace) (addr : Address) :
    t.mem.perm addr = s.mem.perm addr := by
  rw [execution.memory, writeBytes_perm]

theorem peer_writes {s : State} (writes : List Address) (peer : PeerWrites s writes) {event : Access}
    (granted : Granted s event) :
    (∀ i < 4, event.pc + BitVec.ofNat 64 i ∉ writes) ∧
    (∀ a w, event.read = some (a, w) → ∀ i < w, a + BitVec.ofNat 64 i ∉ writes) ∧
    (∀ a w, event.write = some (a, w) → ∀ i < w, a + BitVec.ofNat 64 i ∉ writes) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi inside
    apply peer _ inside
    exact granted.1.elim (fun base => .inl (base i hi)) (fun child => .inr (.inl (child i hi)))
  · intro a w read i hi inside
    apply peer _ inside
    rcases (granted.2.2.1 a w read).2 with target | remote | privateStack
    · exact .inr (.inr (.inl (target i hi)))
    · exact .inr (.inr (.inr (.inl (remote i hi))))
    · exact .inr (.inr (.inr (.inr (privateStack i hi))))
  · intro a w write i hi inside
    exact peer _ inside (.inr (.inr (.inr (.inr ((granted.2.2.2 a w write).2 i hi)))))

end Discv5.LookupDistances.ARM64
