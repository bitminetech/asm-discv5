import Proofs.Discv5StoreBEARM64Replay

namespace Discv5.StoreBE.ARM64

open Arm64

private theorem noHooks (base address : BitVec 64) : (program base).externAt? address = none := rfl

private theorem step_unique {base : BitVec 64} {s t u : State}
    (left : Step (program base) s t) (right : Step (program base) s u) : t = u := by
  cases left with
  | exec running decoded =>
    cases right with
    | exec _ other =>
      cases Option.some.inj (decoded.symm.trans other)
      rfl
    | halt_unmapped _ absent _ => rw [decoded] at absent; contradiction
    | extern _ hooked _ _ => rw [noHooks] at hooked; contradiction
    | extern_fault _ hooked _ => rw [noHooks] at hooked; contradiction
  | halt_unmapped _ absent _ =>
    cases right with
    | exec _ decoded => rw [decoded] at absent; contradiction
    | halt_unmapped => rfl
    | extern _ hooked _ _ => rw [noHooks] at hooked; contradiction
    | extern_fault _ hooked _ => rw [noHooks] at hooked; contradiction
  | extern _ hooked _ _ => rw [noHooks] at hooked; contradiction
  | extern_fault _ hooked _ => rw [noHooks] at hooked; contradiction

theorem retires_first_unique {base : BitVec 64} {s t u : State}
    {n m : Nat} {a b : List Observation} {dest : BitVec 64}
    (left : Retires (program base) n a s t) (right : Retires (program base) m b s u)
    (endLeft : t.pc = dest) (endRight : u.pc = dest)
    (preLeft : ∀ e ∈ a, e.fetch ≠ dest) (preRight : ∀ e ∈ b, e.fetch ≠ dest) :
    t = u ∧ n = m ∧ a = b := by
  induction left generalizing m b u with
  | refl =>
    cases right with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | step => exact False.elim ((preRight _ List.mem_cons_self) endLeft)
  | step transition leftTail ih =>
    cases right with
    | refl => exact False.elim ((preLeft _ List.mem_cons_self) endRight)
    | step other rightTail =>
      have next := step_unique transition other
      cases next
      obtain ⟨states, steps, events⟩ := ih rightTail endLeft endRight
        (fun e h => preLeft e (List.mem_cons_of_mem _ h))
        (fun e h => preRight e (List.mem_cons_of_mem _ h))
      exact ⟨states, congrArg Nat.succ steps, congrArg (fun rest => _ :: rest) events⟩

theorem trace_fetches {base pointer : BitVec 64} {n : Nat} {e : Observation}
    (site : e ∈ publicTrace base pointer n) :
    ∃ i, i < 7 ∧ e.fetch = base + BitVec.ofNat 64 (4 * i) := by
  have loop (remaining : Nat) (p : BitVec 64) (o : Observation) (h : o ∈ loopTrace base remaining p) :
      ∃ i, i < 7 ∧ o.fetch = base + BitVec.ofNat 64 (4 * i) := by
    induction remaining generalizing p with
    | zero =>
      simp [loopTrace, returnSites] at h
      rcases h with rfl | rfl
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨6, by decide, rfl⟩
    | succ rem ih =>
      rw [loopTrace, List.mem_append] at h
      rcases h with h | tail
      · simp [storeSite] at h
        rcases h with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
        · exact ⟨3, by decide, rfl⟩
        · exact ⟨4, by decide, rfl⟩
        · exact ⟨5, by decide, rfl⟩
      · exact ih _ tail
  simp only [publicTrace, List.mem_cons] at site
  rcases site with rfl | tail
  · exact ⟨0, by decide, by simp⟩
  · exact loop _ _ _ tail

theorem trace_writes (base pointer : BitVec 64) (n : Nat) :
    (publicTrace base pointer n).filterMap Observation.write =
      (List.range n).map (fun i => pointer + BitVec.ofNat 64 i) := by
  have loop (p : BitVec 64) (k : Nat) :
      (loopTrace base k p).filterMap Observation.write =
        (List.range k).map (fun i => p + BitVec.ofNat 64 i) := by
    induction k generalizing p with
    | zero => rfl
    | succ k ih =>
      simp [loopTrace, storeSite, ih, List.range_succ_eq_map, List.map_map, Function.comp_def,
        BitVec.ofNat_add, BitVec.add_assoc]
      intro i _
      exact BitVec.add_comm _ _
  exact loop pointer n

theorem trace_leaf (base pointer : BitVec 64) (n : Nat) :
    ∀ o ∈ publicTrace base pointer n, o.leaf = true := by
  have loop (p : BitVec 64) (k : Nat) : ∀ o ∈ loopTrace base k p, o.leaf = true := by
    induction k generalizing p with
    | zero => simp [loopTrace, returnSites]
    | succ k ih =>
      simp [loopTrace, storeSite]
      exact ih _
  simp [publicTrace]
  exact loop _ _

theorem trace_granted (base pointer : BitVec 64) (n : Nat) :
    ∀ o ∈ publicTrace base pointer n, o.granted = true := by
  have loop (p : BitVec 64) (k : Nat) : ∀ o ∈ loopTrace base k p, o.granted = true := by
    induction k generalizing p with
    | zero => simp [loopTrace, returnSites]
    | succ k ih =>
      simp [loopTrace, storeSite]
      exact ih _
  simp [publicTrace]
  exact loop _ _

theorem write8_perm (m : Memory) (p a : BitVec 64) (b : BitVec 8) :
    (m.write8 p b).perm a = m.perm a := by
  by_cases eq : a = p
  · subst a
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells p with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

theorem writeBytes_perm (m : Memory) (p a : BitVec 64) (bytes : List (BitVec 8)) :
    (m.writeBytes p bytes).perm a = m.perm a := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b rest ih => exact (ih (m.write8 p b) (p + 1#64)).trans (write8_perm m p a b)

private theorem nextOffset (p : BitVec 64) (i : Nat) :
    p + 1#64 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (1 + i) := by
  rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

private theorem writeBytes_cell_outside (m : Memory) (p a : BitVec 64) (bytes : List (BitVec 8))
    (outside : ∀ i, i < bytes.length → a ≠ p + BitVec.ofNat 64 i) :
    (m.writeBytes p bytes).cells a = m.cells a := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b rest ih =>
    have head : a ≠ p := by simpa using outside 0 (by simp)
    have tail (i : Nat) (valid : i < rest.length) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [nextOffset]
      exact outside (1 + i) (by simp; omega)
    rw [Memory.writeBytes, ih (m.write8 p b) (p + 1#64) tail]
    simp [Memory.write8, head]

theorem writeBytes_read (m : Memory) (p : BitVec 64) (bytes : List (BitVec 8))
    (bound : bytes.length ≤ 8) :
    (m.writeBytes p bytes).readBytes p bytes.length = bytes := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b rest ih =>
    have outside (i : Nat) (valid : i < rest.length) : p ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [nextOffset]
      intro eq
      have zero : 0#64 = BitVec.ofNat 64 (1 + i) :=
        (BitVec.add_right_inj p).mp (by simpa only [BitVec.add_zero] using eq)
      have h := congrArg BitVec.toNat zero
      have range : 1 + i < 2 ^ 64 := by simp at bound; omega
      simp [Nat.mod_eq_of_lt range] at h
      omega
    have headCell := writeBytes_cell_outside (m.write8 p b) (p + 1#64) p rest outside
    have head : ((m.write8 p b).writeBytes (p + 1#64) rest).read8 p = b := by
      unfold Memory.read8
      rw [headCell]
      simp [Memory.write8]
    simp only [Memory.writeBytes, List.length_cons, Memory.readBytes, head, List.cons.injEq]
    exact ⟨True.intro, ih _ _ (by simp at bound; omega)⟩

theorem write8_commute (m : Memory) (a b : BitVec 64) (left right : BitVec 8) (disjoint : a ≠ b) :
    (m.write8 a left).write8 b right = (m.write8 b right).write8 a left := by
  ext p
  by_cases x : p = a
  · subst p
    simp [Memory.write8, Memory.rawPerm, disjoint]
  · by_cases y : p = b
    · subst p
      simp [Memory.write8, Memory.rawPerm, disjoint.symm]
    · simp [Memory.write8, x, y]

theorem writeBytes_commute_patch (m : Memory) (p a : BitVec 64)
    (bytes : List (BitVec 8)) (b : BitVec 8)
    (apart : ∀ i, i < bytes.length → a ≠ p + BitVec.ofNat 64 i) :
    (m.write8 a b).writeBytes p bytes = (m.writeBytes p bytes).write8 a b := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons front rest ih =>
    have head : a ≠ p := by simpa using apart 0 (by simp)
    have tail (i : Nat) (valid : i < rest.length) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [nextOffset]
      exact apart (1 + i) (by simp; omega)
    simp only [Memory.writeBytes]
    rw [write8_commute _ _ _ _ _ head]
    exact ih _ _ tail

theorem retires_stepsUntil {base dest : BitVec 64} {s t : State}
    {n : Nat} {trace : List Observation}
    (run : Retires (program base) n trace s t) (before : ∀ e ∈ trace, e.fetch ≠ dest) :
    StepsUntil (program base) (fun st => st.pc = dest) s t := by
  induction run with
  | refl => exact .refl _
  | step transition tail ih =>
    exact .step (before _ List.mem_cons_self) transition
      (ih fun e member => before e (List.mem_cons_of_mem _ member))

theorem stepsUntil_retires {base dest : BitVec 64} {s t : State}
    (run : StepsUntil (program base) (fun st => st.pc = dest) s t) :
    ∃ n trace, Retires (program base) n trace s t ∧
      (∀ e ∈ trace, e.fetch ≠ dest) := by
  induction run with
  | refl => exact ⟨0, [], .refl _, by simp⟩
  | step before transition _ ih =>
    obtain ⟨n, trace, retired, noReturn⟩ := ih
    refine ⟨n + 1, _, .step transition retired, ?_⟩
    intro event member
    rcases List.mem_cons.mp member with rfl | tail
    · exact before
    · exact noReturn event tail

end Discv5.StoreBE.ARM64
