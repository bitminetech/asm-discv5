import ImportedProofs.Discv5ENRDecode.ARM64LazyReplay

namespace Discv5.ENRDecode.ARM64

open Arm64 Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384

def Written (known : BitVec 64 → Prop) (event : Rlp.Baseline.Event) (a : BitVec 64) : Prop :=
  known a ∨ a ∈ event.writes

def ReplayReady (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) :
    List Rlp.Baseline.Event → Prop
  | [] => True
  | event :: tail =>
      (∀ a ∈ event.reads, paint a = true → known a) ∧ ReplayReady paint (Written known event) tail

def replayWritten (known : BitVec 64 → Prop) : List Rlp.Baseline.Event → BitVec 64 → Prop
  | [] => known
  | event :: tail => replayWritten (Written known event) tail

theorem replayReady_append (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (left right : List Rlp.Baseline.Event) :
    ReplayReady paint known (left ++ right) ↔
      ReplayReady paint known left ∧ ReplayReady paint (replayWritten known left) right := by
  induction left generalizing known with
  | nil => simp [ReplayReady, replayWritten]
  | cons event tail ih => simp [ReplayReady, replayWritten, ih, and_assoc]

theorem returnsTo_setMem (inst : Instr) (s : State) (m : Memory) (ret : BitVec 64) :
    returnsTo inst (s.setMem m) ret = returnsTo inst s ret := by
  unfold returnsTo
  split <;> rfl

/-- Replay an existing protected execution against original memory. The replay
keeps every fetch, data access, timing observation and return decision. -/
theorem replayPath {P : BitVec 64 → Prop} {base ret : BitVec 64} {before final : State}
    {trace : List Rlp.Baseline.Event} (path : ProtectedPath P base ret before trace final)
    (paint : BitVec 64 → Bool) :
    ∀ (s : State) (known : BitVec 64 → Prop),
      before = s.setMem (eagerOn paint s.mem) →
      (∀ a, known a → s.mem.isLazyFree a = false) →
      ReplayReady paint known trace →
      ∃ result, ProtectedPath P base ret s trace result ∧
        final = result.setMem (eagerOn paint result.mem) ∧
        ∀ a, replayWritten known trace a → result.mem.isLazyFree a = false := by
  induction path with
  | @finish before inst next one done =>
    intro s known initial clean ready
    subst before
    rw [observation_setMem] at ready ⊢
    obtain ⟨first, nextEq⟩ := replayRetirement paint one
      (readBefore_of_observation fun a taken marked => clean a (ready.1 a taken marked))
    have live := (retire_sound first.retired).2.2
    refine ⟨replayExec inst s, .finish first ?_, nextEq, ?_⟩
    · simpa only [nextEq, returnsTo_setMem] using done
    · intro a available
      rcases available with old | new
      · exact replayExec_eager s inst a first.classOK live (.inl (clean _ old))
      · exact replayExec_eager s inst a first.classOK live (.inr new)
  | @more before inst next trace final one go tail ih =>
    intro s known initial clean ready
    subst before
    rw [observation_setMem] at ready ⊢
    obtain ⟨first, nextEq⟩ := replayRetirement paint one
      (readBefore_of_observation fun a taken marked => clean a (ready.1 a taken marked))
    have live := (retire_sound first.retired).2.2
    have nextClean : ∀ a, Written known (observation inst s) a →
        (replayExec inst s).mem.isLazyFree a = false := by
      intro a available
      rcases available with old | new
      · exact replayExec_eager s inst a first.classOK live (.inl (clean _ old))
      · exact replayExec_eager s inst a first.classOK live (.inr new)
    obtain ⟨result, remaining, outEq, outClean⟩ := ih _ _ nextEq nextClean ready.2
    exact ⟨result, .more first (by simpa only [nextEq, returnsTo_setMem] using go) remaining, outEq, outClean⟩

theorem ready_of_accessTrace {read write known : BitVec 64 → Prop}
    {written : List (BitVec 64)} {trace : List Rlp.Baseline.Event}
    (access : AccessTrace read write written trace) (paint : BitVec 64 → Bool)
    (readable : ∀ a, read a → paint a = true → known a)
    (prior : ∀ a ∈ written, known a) : ReplayReady paint known trace := by
  induction trace generalizing known written with
  | nil => trivial
  | cons event tail ih =>
    obtain ⟨reads, _, rest⟩ := access
    refine ⟨?_, ih rest (fun a h tag => .inl (readable a h tag)) ?_⟩
    · intro a present tag
      exact (reads a present).elim (fun needed => readable a needed tag) (prior a)
    · intro a present
      exact (List.mem_append.mp present).elim Or.inr (fun h => .inl (prior a h))

theorem eager_after_replay {known : BitVec 64 → Prop} {trace : List Rlp.Baseline.Event} {a : BitVec 64}
    (h : known a) : replayWritten known trace a := by
  induction trace generalizing known with
  | nil => exact h
  | cons event tail ih => exact ih (known := Written known event) (.inl h)

theorem replayWritten_iff {known : BitVec 64 → Prop} {trace : List Rlp.Baseline.Event} {a : BitVec 64} :
    replayWritten known trace a ↔ known a ∨ ∃ event ∈ trace, a ∈ event.writes := by
  induction trace generalizing known with
  | nil => simp [replayWritten]
  | cons event tail ih =>
    rw [replayWritten, ih]
    simp only [Written, List.mem_cons]
    constructor
    · rintro ((initial | head) | ⟨later, taken, writes⟩)
      · exact .inl initial
      · exact .inr ⟨event, .inl rfl, head⟩
      · exact .inr ⟨later, .inr taken, writes⟩
    · rintro (initial | ⟨taken, (rfl | tailMem), writes⟩)
      · exact .inl (.inl initial)
      · exact .inl (.inr writes)
      · exact .inr ⟨taken, tailMem, writes⟩

theorem ready_iff_prior_read {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    {trace : List Rlp.Baseline.Event} :
    ReplayReady paint known trace ↔
      ∀ prior event suffix, trace = prior ++ event :: suffix →
        ∀ a ∈ event.reads, paint a = true → replayWritten known prior a := by
  constructor
  · intro ready prior event suffix parts a reads painted
    rw [parts, replayReady_append] at ready
    exact ready.2.1 a reads painted
  · intro atRead
    induction trace generalizing known with
    | nil => trivial
    | cons event tail ih =>
      refine ⟨atRead [] event tail rfl, ih ?_⟩
      intro history next later split
      exact atRead (event :: history) next later (congrArg (event :: ·) split)

theorem allEager_iff (m : Memory) (base : BitVec 64) (n : Nat) :
    m.allNoLazyFree base n = true ↔ ∀ i < n, m.isLazyFree (base + BitVec.ofNat 64 i) = false := by
  have next (base : BitVec 64) (i : Nat) :
      base + BitVec.ofNat 64 (i + 1) = base + 1#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, BitVec.add_assoc base, BitVec.add_comm 1#64]
  induction n generalizing base with
  | zero => simp [Memory.allNoLazyFree]
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨here, tail⟩ i fit
      cases i with
      | zero => simpa using here
      | succ j =>
        rw [next base j]
        exact tail j (by omega)
    · intro all
      refine ⟨by simpa using all 0 (by omega), fun i fit => ?_⟩
      rw [← next base i]
      exact all (i + 1) (by omega)

theorem eager_read (paint : BitVec 64 → Bool) {m : Memory} {a : BitVec 64} {n : Nat}
    (read : (eagerOn paint m).canRead a n = true)
    (actual : ∀ i < n, m.isLazyFree (a + BitVec.ofNat 64 i) = false) :
    m.canRead a n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, eagerOn_allPerm] at read ⊢
  exact ⟨read.1, (allEager_iff _ _ _).mpr actual⟩

theorem eagerOn_preserves_read (paint : BitVec 64 → Bool) {m : Memory} {a : BitVec 64} {n : Nat}
    (read : m.canRead a n = true) : (eagerOn paint m).canRead a n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, eagerOn_allPerm] at read ⊢
  refine ⟨read.1, (allEager_iff _ _ _).mpr fun i bound => ?_⟩
  have old := (allEager_iff _ _ _).mp read.2 i bound
  unfold Memory.isLazyFree at old ⊢
  rwa [eagerOn_cells (.inr old)]

end Discv5.ENRDecode.ARM64
