import Proofs.Discv5EntrySetARM64Run
import Proofs.Discv5CopyARM64Trace

namespace Discv5.EntrySet.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.Zero.ARM64 (Within)

def AllGranted (s : State) (events : List Event) : Prop := ∀ e ∈ events, Granted s e

theorem AllGranted.append {s : State} {xs ys : List Event}
    (x : AllGranted s xs) (y : AllGranted s ys) : AllGranted s (xs ++ ys) := by
  intro e seen
  rcases List.mem_append.mp seen with h | h
  · exact x e h
  · exact y e h

theorem AllGranted.cons {s : State} {x : Event} {xs : List Event}
    (one : Granted s x) (rest : AllGranted s xs) : AllGranted s (x :: xs) := by
  intro e seen
  rcases List.mem_cons.mp seen with rfl | h
  · exact one
  · exact rest e h

theorem AllGranted.nil (s : State) : AllGranted s [] := fun _ seen => by cases seen

private theorem start_offset {r : Region} {a : Address} (valid : r.Valid) (inside : r.Contains a) :
    a = r.base + BitVec.ofNat 64 (a.toNat - r.base.toNat) := by
  change r.base.toNat + r.size ≤ 2^64 at valid
  change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size at inside
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.toNat - r.base.toNat < 2^64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + (a.toNat - r.base.toNat) < 2^64)]
  omega

theorem spanFromWithin {r : Region} (valid : r.Valid) {a : Address} {n : Nat}
    (included : ∀ i < n, Within r.base r.size (a + BitVec.ofNat 64 i)) : Span r a n :=
  fun i hi => within_region r valid (included i hi)

private theorem bytes_readable (m : Memory) (a : Address) (n : Nat)
    (bytes : ∀ i < n, m.canRead (a + BitVec.ofNat 64 i) 1 = true) : m.canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have first : m.canRead a 1 = true := by simpa using bytes 0 (by omega)
    have rest : m.canRead (a + 1#64) n = true := by
      apply ih
      intro i hi
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact bytes (1+i) (by omega)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_true,
      Bool.and_eq_true] at first
    simp only [Memory.canRead, Bool.and_eq_true] at rest
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_eq_true]
    exact ⟨⟨first.1, rest.1⟩, first.2, rest.2⟩

private theorem bytes_writable (m : Memory) (a : Address) (n : Nat)
    (bytes : ∀ i < n, m.canWrite (a + BitVec.ofNat 64 i) 1 = true) : m.canWrite a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have first : m.canWrite a 1 = true := by simpa using bytes 0 (by omega)
    have rest : m.canWrite (a + 1#64) n = true := by
      apply ih
      intro i hi
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact bytes (1+i) (by omega)
    simp only [Memory.canWrite, Memory.allPerm, Bool.and_true] at first
    exact Bool.and_eq_true_iff.mpr ⟨first, rest⟩

theorem readSpan {s : State} (entry : Entry s) {r : Region} {a : Address} {n : Nat}
    (loan : r ∈ readRegions s) (span : Span r a n) :
    (∃ r ∈ readRegions s, Span r a n) ∧ s.mem.canRead a n = true := by
  refine ⟨⟨r, loan, span⟩, bytes_readable _ _ _ ?_⟩
  intro i hi
  have member := span i hi
  have address := start_offset (entry.readValid r loan) member
  have fit : (a + BitVec.ofNat 64 i).toNat-r.base.toNat + 1 ≤ r.size := by
    unfold Region.Contains at member
    omega
  rw [address]
  exact read_piece s.mem r fit (entry.readGrant r loan)

theorem writeSpan {s : State} (entry : Entry s) {r : Region} {a : Address} {n : Nat}
    (loan : r ∈ writeRegions s) (span : Span r a n) :
    (∃ r ∈ writeRegions s, Span r a n) ∧ s.mem.canWrite a n = true := by
  have readable : r ∈ readRegions s := by
    simp only [writeRegions, List.mem_cons, List.not_mem_nil, or_false] at loan
    rcases loan with rfl | rfl <;> simp [readRegions]
  refine ⟨⟨r, loan, span⟩, bytes_writable _ _ _ ?_⟩
  intro i hi
  have member := span i hi
  have address := start_offset (entry.readValid r readable) member
  have fit : (a + BitVec.ofNat 64 i).toNat-r.base.toNat + 1 ≤ r.size := by
    unfold Region.Contains at member
    omega
  rw [address]
  exact write_piece s.mem r fit (entry.writeGrant r loan)

theorem callerGrant {s : State} (entry : Entry s) (i : Site) {read write : Option (Address × Nat)}
    (r : ∀ a w, read = some (a,w) → ∃ r ∈ readRegions s, Span r a w)
    (q : ∀ a w, write = some (a,w) → ∃ r ∈ writeRegions s, Span r a w) :
    Granted s (.caller ⟨sitePC s.pc i, read, write⟩) := by
  refine ⟨?_, (entry.callerImage i).2.1, ?_, ?_⟩
  · intro k hk
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (entry.codeValid (code s) (by simp [textRegions]))
      (by have := i.isLt; change 4*i.val+k < 324; omega)
  · intro a w hit
    obtain ⟨loan, allowed, span⟩ := r _ _ hit
    exact readSpan entry allowed span
  · intro a w hit
    obtain ⟨loan, allowed, span⟩ := q _ _ hit
    exact writeSpan entry allowed span

theorem marked_grant {s : State} (entry : Entry s) (i : Site) : Granted s (marked s i) :=
  callerGrant entry i (fun _ _ hit => by cases hit) (fun _ _ hit => by cases hit)

theorem marked_list_grant {s : State} (entry : Entry s) (sites : List Site) :
    AllGranted s (sites.map (marked s)) := by
  intro e seen
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp seen
  exact marked_grant entry i

theorem read_grant {s : State} (entry : Entry s) (i : Site) {a : Address} {w : Nat} {r : Region}
    (loan : r ∈ readRegions s) (span : Span r a w) :
    Granted s (.caller ⟨sitePC s.pc i, some (a,w), none⟩) := by
  apply callerGrant entry i _ (fun _ _ hit => by cases hit)
  intro p n hit
  cases hit
  exact ⟨r, loan, span⟩

theorem write_grant {s : State} (entry : Entry s) (i : Site) {a : Address} {w : Nat} {r : Region}
    (loan : r ∈ writeRegions s) (span : Span r a w) :
    Granted s (.caller ⟨sitePC s.pc i, none, some (a,w)⟩) := by
  apply callerGrant entry i (fun _ _ hit => by cases hit)
  intro p n hit
  cases hit
  exact ⟨r, loan, span⟩

theorem copy_grant {s : State} (entry : Entry s) {src dst : Address} {n : Nat} {r w : Region}
    (read : r ∈ readRegions s) (write : w ∈ writeRegions s)
    (inSource : ∀ a, Within src n a → r.Contains a)
    (inDest : ∀ a, Within dst n a → w.Contains a) :
    AllGranted s ((Discv5.Copy.ARM64.callTrace (copyPC s.pc) dst src n).map Event.copy) := by
  intro event seen
  obtain ⟨e, member, rfl⟩ := List.mem_map.mp seen
  obtain ⟨site, fromSource, toDest⟩ := Discv5.Copy.ARM64.callFacts member
  refine ⟨spanFromWithin (entry.codeValid (copyCode s) (by simp [textRegions]))
    (fun i hi => site.code_byte hi), ?_, ?_, ?_⟩
  · obtain ⟨i, address, _⟩ := site
    rw [address]
    exact (entry.copyImage i).2.1
  · intro a width hit
    exact readSpan entry read (fun i hi => inSource _ (fromSource a width hit i hi))
  · intro a width hit
    exact writeSpan entry write (fun i hi => inDest _ (toDest a width hit i hi))

end Discv5.EntrySet.ARM64
