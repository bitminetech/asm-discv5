import Proofs.Discv5BucketARM64Compose

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (canRead_split writeBytes_allPerm writeBytes_perm)

private theorem same_read_grant (a b : Memory) (base : Address) (width : Nat)
    (same : ∀ i < width, a.cells (base + BitVec.ofNat 64 i) = b.cells (base + BitVec.ofNat 64 i)) :
    a.canRead base width = b.canRead base width := by
  induction width generalizing base with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm n 1, canRead_split, canRead_split]
    have cell : a.cells base = b.cells base := by simpa using same 0 (by omega)
    have head : a.canRead base 1 = b.canRead base 1 := by
      simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.perm,
        Memory.isLazyFree, cell]
    rw [head, ih]
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same (1 + i) (by omega)

private theorem stack_write {s : State} (entry : Entry s) (off : Nat) (fit : off + 16 ≤ 96) :
    Writable s ((stack s).base + BitVec.ofNat 64 off) 16 := by
  refine ⟨stack_grant entry [] off 16 fit, ?_⟩
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (stack_valid entry) (by change off + i < 96; omega)

private theorem stack_read {s : State} (entry : Entry s) (off : Nat) (fit : off + 16 ≤ 96) :
    Readable s ((stack s).base + BitVec.ofNat 64 off) 16 := by
  have allowed (i : Nat) (hi : i < 16) :
      (stack s).Contains ((stack s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (stack_valid entry) (by change off + i < 96; omega)
  refine ⟨read_from_byte_grants _ _ 16 ?_, .inr (.inr allowed)⟩
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.stackRead (off + i) (by omega)

private theorem caller_grant {s : State} (entry : Entry s) (i : Fin 18)
    (read write : Option (Address × Nat))
    (reads : ∀ a w, read = some (a, w) → Readable s a w)
    (writes : ∀ a w, write = some (a, w) → Writable s a w) :
    Granted s ⟨s.pc + BitVec.ofNat 64 (4 * i.val), read, write⟩ := by
  refine ⟨.inl ?_, (entry.callerImage i).2.1, reads, writes⟩
  intro j hj
  change (callerCode s).Contains ((callerCode s).base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in entry.callerCodeValid (by change 4 * i.val + j < 72; have := i.isLt; omega)

private theorem plain_grant {s : State} (entry : Entry s) (i : Fin 18) :
    Granted s ⟨s.pc + BitVec.ofNat 64 (4 * i.val), none, none⟩ :=
  caller_grant entry i none none (by simp) (by simp)

private theorem spill_grant {s : State} (entry : Entry s) (i : Fin 18) (off : Nat)
    (fit : off + 16 ≤ 96) :
    Granted s ⟨s.pc + BitVec.ofNat 64 (4 * i.val), none,
      some ((stack s).base + BitVec.ofNat 64 off, 16)⟩ := by
  apply caller_grant entry i _ _ (by simp)
  intro a w same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  exact stack_write entry off fit

private theorem reload_grant {s : State} (entry : Entry s) (i : Fin 18) (off : Nat)
    (fit : off + 16 ≤ 96) :
    Granted s ⟨s.pc + BitVec.ofNat 64 (4 * i.val),
      some ((stack s).base + BitVec.ofNat 64 off, 16), none⟩ := by
  apply caller_grant entry i _ _ _ (by simp)
  intro a w same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  exact stack_read entry off fit

private theorem saves_granted {s : State} (entry : Entry s) (n : Nat) (bound : n ≤ 5)
    {event : Access} (member : event ∈ saveTrace s n) : Granted s event := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [saveTrace, List.mem_append, List.mem_singleton] at member
    rcases member with inside | rfl
    · exact ih (by omega) inside
    · exact spill_grant entry ⟨n + 2, by omega⟩ (16 * (n + 1)) (by omega)

theorem head_granted {s : State} (entry : Entry s) {event : Access}
    (member : event ∈ headTrace s) : Granted s event := by
  simp only [headTrace, setupTrace, List.cons_append, List.nil_append,
    List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | middle | rfl | rfl
  · have grant := spill_grant entry 0 0 (by decide)
    change Granted s ⟨s.pc + 0#64, none, some ((stack s).base + 0#64, 16)⟩ at grant
    simpa only [BitVec.add_zero] using grant
  · exact plain_grant entry 1
  · exact saves_granted entry 5 (by decide) middle
  · exact plain_grant entry 7
  · exact plain_grant entry 8

private theorem restoration_granted {s : State} (entry : Entry s) (n : Nat) (fit : n < 5) :
    Granted s (restorationEvent s n) := by
  have pc : 4 * (11 + n) = 44 + 4 * n := by omega
  unfold restorationEvent slot
  rw [← pc]
  exact reload_grant entry ⟨11 + n, by omega⟩ (8 * (2 * (5 - n))) (by omega)

theorem tail_granted {s : State} (entry : Entry s) {event : Access}
    (member : event ∈ tailTrace s) : Granted s event := by
  simp only [tailTrace, restorationTrace, returnTrace, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain_grant entry 9
  · exact plain_grant entry 10
  · exact restoration_granted entry 0 (by decide)
  · exact restoration_granted entry 1 (by decide)
  · exact restoration_granted entry 2 (by decide)
  · exact restoration_granted entry 3 (by decide)
  · exact restoration_granted entry 4 (by decide)
  · have grant := reload_grant entry 16 0 (by decide)
    change Granted s ⟨s.pc + 64, some ((stack s).base + 0#64, 16), none⟩ at grant
    simpa only [BitVec.add_zero] using grant
  · exact plain_grant entry 17

theorem log_granted {s : State} (entry : Entry s) {e : Discv5.LogDistance.ARM64.Access}
    (grant : Discv5.LogDistance.ARM64.Granted (entered s) e) : Granted s (logAccess e) := by
  obtain ⟨code, executable, data⟩ := grant
  refine ⟨.inr code, ?_, ?_, by simp [logAccess]⟩
  · change s.mem.canExec e.1 4 = true
    change (s.mem.writeBytes (stack s).base (savedBytes s 6)).canExec e.1 4 = true at executable
    simp only [Memory.canExec, writeBytes_allPerm] at executable
    exact executable
  · intro addr width observed
    obtain ⟨_, valid, footprint⟩ := data addr width observed
    change (∀ j < width, (localId s).Contains (addr + BitVec.ofNat 64 j)) ∨
      (∀ j < width, (candidateId s).Contains (addr + BitVec.ofNat 64 j)) at footprint
    refine ⟨?_, ?_⟩
    · have unchanged := same_read_grant (entered s).mem s.mem addr width (fun j hj => by
        apply spill_cells entry
        intro stacked
        obtain ⟨_, _, left, right⟩ := entry.stackSeparate _ stacked
        rcases footprint with loan | loan
        · exact left (loan j hj)
        · exact right (loan j hj))
      rw [← unchanged]
      exact valid
    · rcases footprint with left | right
      · exact .inl left
      · exact .inr (.inl right)

end Discv5.Bucket.ARM64
