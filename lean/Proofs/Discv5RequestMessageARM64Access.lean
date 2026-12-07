import Proofs.Discv5RequestMessageARM64Calls

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

def TraceGranted (s : State) (events : List Access) : Prop :=
  ∀ event ∈ events, Granted s event

theorem grants_append {s : State} {left right : List Access}
    (before : TraceGranted s left) (after : TraceGranted s right) : TraceGranted s (left ++ right) := by
  intro e seen
  rcases List.mem_append.mp seen with left | right
  · exact before e left
  · exact after e right

theorem grants_cons {s : State} {e : Access} {tail : List Access}
    (first : Granted s e) (rest : TraceGranted s tail) : TraceGranted s (e :: tail) := by
  intro event seen
  rcases List.mem_cons.mp seen with rfl | seen
  · exact first
  · exact rest event seen

theorem grants_nil (s : State) : TraceGranted s [] := by simp [TraceGranted]

theorem caller_fetch {s : State} (entry : Entry s) (j : Site) :
    s.mem.canExec (sitePC s.pc j) 4 = true ∧
      ∀ i < 4, inCode s (sitePC s.pc j + BitVec.ofNat 64 i) := by
  refine ⟨caller_exec entry j, ?_⟩
  intro i hi
  refine ⟨callerCode s, by simp [code], ?_⟩
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply offset_in entry.callerValid
  change 4 * j.val + i < 224
  have := j.isLt
  omega

theorem grant_plain {s : State} (entry : Entry s) (j : Site) : Granted s (plain s.pc j) := by
  exact ⟨(caller_fetch entry j).1, (caller_fetch entry j).2, by simp [plain], by simp [plain]⟩

theorem grant_read {s : State} (entry : Entry s) (j : Site) {a : Address} {n : Nat}
    (grant : ∀ i < n, let p := a + BitVec.ofNat 64 i
      (inInput s p ∨ inFrame s p ∨ (temporary s).Contains p) ∧ s.mem.canRead p 1 = true) :
    Granted s (readEvent s.pc j a n) := by
  refine ⟨(caller_fetch entry j).1, (caller_fetch entry j).2, ?_, by simp [readEvent]⟩
  intro ptr size eq
  have pair : (a, n) = (ptr, size) := Option.some.inj eq
  cases pair
  exact grant

theorem grant_write {s : State} (entry : Entry s) (j : Site) {a : Address} {n : Nat}
    (grant : ∀ i < n, let p := a + BitVec.ofNat 64 i
      owned s p ∧ s.mem.canWrite p 1 = true) : Granted s (writeEvent s.pc j a n) := by
  refine ⟨(caller_fetch entry j).1, (caller_fetch entry j).2, by simp [writeEvent], ?_⟩
  intro ptr size eq
  have pair : (a, n) = (ptr, size) := Option.some.inj eq
  cases pair
  exact grant

theorem in_readRegions {s : State} {r : Region} {p : Address}
    (listed : r ∈ readRegions s) (inside : r.Contains p) : inInput s p := by
  simp only [readRegions, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact .inl inside
  · exact .inr (.inl inside)
  · exact .inr (.inr inside)

theorem grant_input {s : State} (entry : Entry s) (j : Site) (r : Region) (off n : Nat)
    (listed : r ∈ readRegions s) (fit : off + n ≤ r.size) :
    Granted s (readEvent s.pc j (r.base + BitVec.ofNat 64 off) n) := by
  apply grant_read entry j
  intro i hi
  dsimp only
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ⟨valid, readable⟩ := loan_read entry listed
  exact ⟨.inl (in_readRegions listed (offset_in valid (by omega))), read_subrange _ _ _ _ _ readable (by omega)⟩

theorem write_subrange (m : Memory) (base : Address) (extent off width : Nat)
    (grant : m.canWrite base extent = true) (fit : off + width ≤ extent) :
    m.canWrite (base + BitVec.ofNat 64 off) width = true := by
  unfold Memory.canWrite at grant ⊢
  have split : extent = off + (width + (extent - off - width)) := by omega
  rw [split, Discv5.Zero.ARM64.allPerm_split (p := off)] at grant
  have tail := (Bool.and_eq_true_iff.mp grant).2
  rw [Discv5.Zero.ARM64.allPerm_split (p := width)] at tail
  exact (Bool.and_eq_true_iff.mp tail).1

theorem grant_temp {s : State} (entry : Entry s) (j : Site) (off n : Nat) (fit : off + n ≤ 37) :
    Granted s (writeEvent s.pc j (source s + BitVec.ofNat 64 off) n) := by
  apply grant_write entry j
  intro i hi
  dsimp only
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨.inr (.inr (.inl (offset_in (temporary_valid entry) (show off + i < 37 by omega)))),
    write_subrange _ _ 37 _ _ entry.temporaryWrite (by omega)⟩

theorem grant_stack_read {s : State} (entry : Entry s) (j : Site) (off n : Nat)
    (fit : off + n ≤ 96) : Granted s (readEvent s.pc j ((stack s).base + BitVec.ofNat 64 off) n) := by
  apply grant_read entry j
  intro i hi
  dsimp only
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨.inr (.inl (.inl (offset_in (stack_valid entry) (show off + i < 96 by omega)))),
    entry.stackRead (off + i) (by omega)⟩

theorem grant_stack_write {s : State} (entry : Entry s) (j : Site) (off n : Nat)
    (fit : off + n ≤ 96) : Granted s (writeEvent s.pc j ((stack s).base + BitVec.ofNat 64 off) n) := by
  apply grant_write entry j
  intro i hi
  dsimp only
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨.inl (offset_in (stack_valid entry) (show off + i < 96 by omega)),
    write_subrange _ _ 96 _ _ entry.stackWrite (by omega)⟩

end Discv5.RequestMessage.ARM64
