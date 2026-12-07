import Requirements.Discv5LogDistanceARM64
import Proofs.Discv5LogDistanceARM64

set_option linter.unusedSimpArgs false

namespace Discv5.LogDistance.ARM64

open Arm64 Discv5.Baseline

private theorem in_region {r : Region} (valid : r.Valid) (i : Nat) (hi : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2 ^ 64 by omega)]
  omega

private theorem code_event {s : State} (entry : Entry s) (k : Fin 16) {x : Access}
    (site : x.1 = s.pc + BitVec.ofNat 64 (4 * k.val))
    (data : ∀ addr width, x.2 = some (addr, width) →
      width = 8 ∧ s.mem.canRead addr width = true ∧
        ((∀ j < width, (leftBuffer s).Contains (addr + BitVec.ofNat 64 j)) ∨
         (∀ j < width, (rightBuffer s).Contains (addr + BitVec.ofNat 64 j)))) :
    Granted s x := by
  refine ⟨?_, site ▸ (entry.loaded k).2.1, data⟩
  intro j hj
  rw [site, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact in_region (r := code s) entry.codeExtent (4 * k.val + j) (by change _ < 64; omega)

private theorem plain_event {s : State} (entry : Entry s) (k : Fin 16) :
    Granted s (s.pc + BitVec.ofNat 64 (4 * k.val), none) :=
  code_event entry k rfl (by simp)

private theorem loan_event {s : State} (entry : Entry s) (k : Fin 16)
    (r : Region) (sub : r = leftBuffer s ∨ r = rightBuffer s) (i : Nat) (hi : i < 4) :
    Granted s (s.pc + BitVec.ofNat 64 (4 * k.val), some (r.base + BitVec.ofNat 64 (8 * i), 8)) := by
  apply code_event entry k rfl
  intro addr width he
  injection he with pair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
  have region : ∀ j < 8, r.Contains (r.base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
    intro j hj
    have extent : r.Valid := by
      rcases sub with rfl | rfl
      · exact entry.leftExtent
      · exact entry.rightExtent
    have size : r.size = 32 := by rcases sub with rfl | rfl <;> rfl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact in_region extent (8 * i + j) (by omega)
  rcases sub with rfl | rfl
  · exact ⟨rfl, entry.leftReadable i hi, .inl region⟩
  · exact ⟨rfl, entry.rightReadable i hi, .inr region⟩

private theorem loop_granted {s : State} (entry : Entry s) {n i : Nat} (bound : i + n ≤ 4)
    {x : Access} (mem : x ∈ loopTrace s.pc (leftBuffer s).base (rightBuffer s).base
      (roundWord s.mem (leftBuffer s).base (rightBuffer s).base) i n) :
    Granted s x := by
  induction n generalizing i with
  | zero =>
    simp only [loopTrace, zeroTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact plain_event entry 11
    · exact plain_event entry 12
  | succ n ih =>
    rw [loopTrace, List.mem_append] at mem
    rcases mem with h | h
    · simp only [scanTrace, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact loan_event entry 2 _ (.inl rfl) i (by omega)
      · exact loan_event entry 3 _ (.inr rfl) i (by omega)
      · exact plain_event entry 4
      · exact plain_event entry 5
      · exact plain_event entry 6
    · split at h
      · rcases List.mem_append.mp h with skip | rest
        · simp only [missTrace, List.mem_cons, List.not_mem_nil, or_false] at skip
          rcases skip with rfl | rfl | rfl | rfl
          · exact plain_event entry 7
          · exact plain_event entry 8
          · exact plain_event entry 9
          · exact plain_event entry 10
        · exact ih (by omega) rest
      · simp only [hitTrace, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact plain_event entry 13
        · exact plain_event entry 14
        · exact plain_event entry 15

private theorem call_granted {s : State} (entry : Entry s) {x : Access} (mem : x ∈ callTrace s) :
    Granted s x := by
  simp only [callTrace, List.mem_cons] at mem
  rcases mem with rfl | rfl | tail
  · simpa using plain_event entry (0 : Fin 16)
  · exact plain_event entry 1
  · exact loop_granted entry (by decide : 0 + 4 ≤ 4) tail

private theorem loop_length {base a b : Address} {w : Nat → BitVec 64} (i n : Nat) :
    (loopTrace base a b w i n).length ≤ 9 * n + 2 := by
  induction n generalizing i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [loopTrace, List.length_append]
    split
    · simp only [scanTrace, missTrace, List.length_append, List.length_cons, List.length_nil]
      have rest := ih (i + 1)
      omega
    · simp only [scanTrace, hitTrace, List.length_cons, List.length_nil]
      omega

private theorem call_length (s : State) : (callTrace s).length ≤ 40 := by
  simp only [callTrace, List.length_cons]
  have len := loop_length (base := s.pc) (a := (leftBuffer s).base)
    (b := (rightBuffer s).base) (w := roundWord s.mem (leftBuffer s).base (rightBuffer s).base) 0 4
  omega

private theorem replay_unique {base stop : Address} {initial a b : State} {xs ys : List Access}
    (first : Retires base initial xs a) (second : Retires base initial ys b)
    (ar : a.pc = stop) (br : b.pc = stop)
    (ax : ∀ ev ∈ xs, ev.1 ≠ stop) (bx : ∀ ev ∈ ys, ev.1 ≠ stop) :
    a = b ∧ xs = ys := by
  induction first generalizing b ys with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next inst _ _ _ _ _ _ => exact False.elim (bx _ List.mem_cons_self ar)
  | next inst live fetch member step frame tail ih =>
    cases second with
    | done => exact False.elim (ax _ List.mem_cons_self br)
    | next otherInst _ otherFetch _ otherStep _ remaining =>
      cases Option.some.inj (fetch.symm.trans otherFetch)
      cases step.symm.trans otherStep
      obtain ⟨rfl, rfl⟩ := ih remaining ar br
        (fun ev h => ax ev (List.mem_cons_of_mem _ h)) (fun ev h => bx ev (List.mem_cons_of_mem _ h))
      exact ⟨rfl, rfl⟩

private theorem first_return {base stop : Address} {s t : State} {xs : List Access}
    (run : Retires base s xs t) (inside : ∀ ev ∈ xs, ev.1 ≠ stop) :
    StepsUntil (program base) (fun u => u.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next inst live fetch _ step _ tail ih =>
    refine .step (inside _ List.mem_cons_self) ?_ (ih (fun ev h => inside ev (List.mem_cons_of_mem _ h)))
    rw [← step]
    exact .exec live fetch

private theorem noHooks (base address : Address) : (program base).externAt? address = none := rfl

private theorem step_deterministic (base : Address) {s a b : State}
    (first : Step (program base) s a) (second : Step (program base) s b) : a = b := by
  cases first <;> cases second <;> simp_all [noHooks]

private theorem raw_unique {base stop : Address} {s a b : State}
    (left : StepsUntil (program base) (fun u => u.pc = stop) s a)
    (right : StepsUntil (program base) (fun u => u.pc = stop) s b)
    (ar : a.pc = stop) (br : b.pc = stop) : a = b := by
  induction left generalizing b with
  | refl =>
    cases right with
    | refl => rfl
    | step outside _ _ => exact False.elim (outside ar)
  | step outside first _ ih =>
    cases right with
    | refl => exact False.elim (outside br)
    | step _ second rest =>
      cases step_deterministic base first second
      exact ih rest ar br

private theorem completed {s : State} (entry : Entry s) :
    ∃ t, Completed s t (callTrace s) ∧
      t.readReg64 (.gpr 0#5) = BitVec.ofNat 64
        (reference (readNodeId s.mem (leftBuffer s).base) (readNodeId s.mem (rightBuffer s).base)) := by
  obtain ⟨t, run, ret, result⟩ := replay entry
  refine ⟨t, ⟨run, ret, ?_⟩, result⟩
  intro ev mem eq
  have here : (code s).Contains ev.1 := by simpa using (call_granted entry mem).1 0 (by decide)
  exact entry.returnOutside (eq ▸ here)

private theorem completed_facts {s t : State} {trace : List Access} (entry : Entry s)
    (run : Completed s t trace) :
    trace = callTrace s ∧
      t.readReg64 (.gpr 0#5) = BitVec.ofNat 64
        (reference (readNodeId s.mem (leftBuffer s).base) (readNodeId s.mem (rightBuffer s).base)) := by
  obtain ⟨_, replayed, value⟩ := completed entry
  obtain ⟨rfl, rfl⟩ := replay_unique run.1 replayed.1 run.2.1 replayed.2.1 run.2.2 replayed.2.2
  exact ⟨rfl, value⟩

private theorem loop_public {base a b : Address} {first second : Nat → BitVec 64} {i n : Nat}
    (same : ∀ j, i ≤ j → j < i + n → first j = second j) :
    loopTrace base a b first i n = loopTrace base a b second i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [loopTrace, same i (by omega) (by omega)]
    rw [ih (fun j lower upper => same j (by omega) (by omega))]

private theorem trace_public {a b : State} (same : SamePublic a b) : callTrace a = callTrace b := by
  rcases same with ⟨pc, left, right, _, _, inputs⟩
  simp only [callTrace, pc, left, right]
  rw [loop_public]
  intro i _ hi
  obtain ⟨l, r⟩ := inputs i (by omega)
  simp [roundWord, left, right] at l r ⊢
  rw [l, r]

private theorem value_public {a b : State} (same : SamePublic a b) :
    reference (readNodeId a.mem (leftBuffer a).base) (readNodeId a.mem (rightBuffer a).base) =
    reference (readNodeId b.mem (leftBuffer b).base) (readNodeId b.mem (rightBuffer b).base) := by
  have input0 := same.2.2.2.2.2 0 (by decide)
  have input1 := same.2.2.2.2.2 1 (by decide)
  have input2 := same.2.2.2.2.2 2 (by decide)
  have input3 := same.2.2.2.2.2 3 (by decide)
  simp only [readNodeId, input0.1, input1.1, input2.1, input3.1,
    input0.2, input1.2, input2.2, input3.2]

private def SameCells (original other : Memory) (base : Address) (n : Nat) : Prop :=
  ∀ j < n, other.cells (base + BitVec.ofNat 64 j) = original.cells (base + BitVec.ofNat 64 j)

private theorem SameCells.permissions {original other : Memory} {base : Address} {n : Nat}
    (stable : SameCells original other base n) (permission : Option Perm → Bool) :
    other.allPerm permission base n = original.allPerm permission base n ∧
      other.allNoLazyFree base n = original.allNoLazyFree base n := by
  induction n generalizing base with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have first : other.cells base = original.cells base := by simpa using stable 0 (by omega)
    obtain ⟨allow, resident⟩ := ih (base := base + 1#64) (by
      intro i hi
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using stable (1 + i) (by omega))
    simp only [Memory.allPerm, Memory.perm, Memory.allNoLazyFree, Memory.isLazyFree, first,
      allow, resident, and_self]

private theorem SameCells.readable {original other : Memory} {base : Address} {n : Nat}
    (stable : SameCells original other base n) :
    other.canRead base n = original.canRead base n := by
  obtain ⟨allow, resident⟩ := stable.permissions (·.r)
  simp [Memory.canRead, allow, resident]

private theorem SameCells.executable {original other : Memory} {base : Address} {n : Nat}
    (stable : SameCells original other base n) :
    other.canExec base n = original.canExec base n :=
  (stable.permissions (·.x)).1

private theorem SameCells.word {original other : Memory} {base : Address}
    (stable : SameCells original other base 4) : other.read32 base = original.read32 base := by
  have h0 := stable 0 (by decide)
  have h1 := stable 1 (by decide)
  have h2 := stable 2 (by decide)
  have h3 := stable 3 (by decide)
  change other.cells (base + 0#64) = original.cells (base + 0#64) at h0
  change other.cells (base + 1#64) = original.cells (base + 1#64) at h1
  change other.cells (base + 2#64) = original.cells (base + 2#64) at h2
  change other.cells (base + 3#64) = original.cells (base + 3#64) at h3
  simp only [Memory.read32, Memory.read8, h0, h1, h2, h3]

private theorem SameCells.doubleword {original other : Memory} {base : Address}
    (stable : SameCells original other base 8) : other.read64 base = original.read64 base := by
  have byte (j : Fin 8) : other.read8 (base + BitVec.ofNat 64 j.val) =
      original.read8 (base + BitVec.ofNat 64 j.val) := by
    simp only [Memory.read8, stable j.val j.isLt]
  simp only [Memory.read64]
  rw [show other.read8 (base + 0#64) = original.read8 (base + 0#64) from byte 0,
    show other.read8 (base + 1#64) = original.read8 (base + 1#64) from byte 1,
    show other.read8 (base + 2#64) = original.read8 (base + 2#64) from byte 2,
    show other.read8 (base + 3#64) = original.read8 (base + 3#64) from byte 3,
    show other.read8 (base + 4#64) = original.read8 (base + 4#64) from byte 4,
    show other.read8 (base + 5#64) = original.read8 (base + 5#64) from byte 5,
    show other.read8 (base + 6#64) = original.read8 (base + 6#64) from byte 6,
    show other.read8 (base + 7#64) = original.read8 (base + 7#64) from byte 7]

private theorem stable_region {s : State} {other : Memory} {r : Region}
    (stable : StableLoan s other) (within : ∀ addr, r.Contains addr → Protected s addr)
    (valid : r.Valid) (i n : Nat) (bound : i + n ≤ r.size) :
    SameCells s.mem other (r.base + BitVec.ofNat 64 i) n := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact stable _ (within _ (in_region valid (i + j) (by omega)))

private theorem transfer_entry {s : State} {other : Memory} (entry : Entry s)
    (stable : StableLoan s other) (returns : other.canExec (continuation s) 4 = true) :
    Entry {s with mem := other} ∧ SamePublic {s with mem := other} s := by
  have codeCells (k : Fin 16) : SameCells s.mem other (s.pc + BitVec.ofNat 64 (4 * k.val)) 4 :=
    stable_region (r := code s) stable (fun _ h => .inl h) entry.codeExtent (4 * k.val) 4
      (by change _ ≤ 64; omega)
  have left (i : Nat) (hi : i < 4) :
      SameCells s.mem other ((leftBuffer s).base + BitVec.ofNat 64 (8 * i)) 8 :=
    stable_region (r := leftBuffer s) stable (fun _ h => .inr (.inl h)) entry.leftExtent (8 * i) 8
      (by change _ ≤ 32; omega)
  have right (i : Nat) (hi : i < 4) :
      SameCells s.mem other ((rightBuffer s).base + BitVec.ofNat 64 (8 * i)) 8 :=
    stable_region (r := rightBuffer s) stable (fun _ h => .inr (.inr h)) entry.rightExtent (8 * i) 8
      (by change _ ≤ 32; omega)
  have loaded : ImageLoaded s.pc other := by
    intro k
    obtain ⟨aligned, exec, image⟩ := entry.loaded k
    exact ⟨aligned, (codeCells k).executable.trans exec, (codeCells k).word.trans image⟩
  refine ⟨⟨entry.live, loaded, entry.codeExtent, entry.leftExtent, entry.rightExtent, ?_, ?_,
    entry.leftAligned, entry.rightAligned, entry.stackAligned, entry.returnOutside,
    entry.returnAligned, returns⟩, ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
  · exact fun i hi => (left i hi).readable.trans (entry.leftReadable i hi)
  · exact fun i hi => (right i hi).readable.trans (entry.rightReadable i hi)
  · intro i hi
    exact ⟨congrArg rev64 (left i hi).doubleword, congrArg rev64 (right i hi).doubleword⟩

private theorem reference_result : requirements.reference := by
  intro s t trace entry run
  exact (completed_facts entry run).2

private theorem abi : requirements.abi := by
  intro s t trace entry run
  have frame := run.1.preserves
  exact ⟨run.2.1, frame.stack, frame.running entry.live, frame⟩

private theorem memory_safety : requirements.memorySafety := by
  intro s t trace entry run
  exact ⟨fun _ h => call_granted entry ((completed_facts entry run).1 ▸ h), run.1.preserves.memory⟩

private theorem termination : requirements.termination := by
  intro s entry
  obtain ⟨t, run, _⟩ := completed entry
  have steps := first_return run.1 run.2.2
  exact ⟨t, callTrace s, run, call_length s, steps, fun _ other ret =>
    raw_unique other steps ret run.2.1⟩

private theorem concurrency : requirements.concurrency := by
  constructor
  · intro s t trace writes entry run peer ev member
    obtain ⟨codeAddr, _, reads⟩ := (memory_safety s t trace entry run).1 ev member
    refine ⟨fun j hj h => peer _ h (.inl (codeAddr j hj)), ?_⟩
    intro addr width observed j hj h
    obtain ⟨_, _, grantedBytes⟩ := reads addr width observed
    rcases grantedBytes with left | right
    · exact peer _ h (.inr (.inl (left j hj)))
    · exact peer _ h (.inr (.inr (right j hj)))
  · intro s other t trace entry stable ret run
    obtain ⟨entry', same⟩ := transfer_entry entry stable ret
    obtain ⟨t', run', value'⟩ := completed entry'
    obtain ⟨traceEq, value⟩ := completed_facts entry run
    rw [traceEq, ← trace_public same]
    exact ⟨t', run', value'.trans ((congrArg (BitVec.ofNat 64) (value_public same)).trans value.symm),
      run'.1.preserves.memory⟩

private theorem public_trace : requirements.publicTrace := by
  intro a b af bf ta tb ea eb same ha hb
  rw [(completed_facts ea ha).1, (completed_facts eb hb).1, trace_public same]

private theorem disclosure : requirements.disclosure := by
  intro a b af bf ta tb ea eb same ha hb
  rw [(completed_facts ea ha).2, (completed_facts eb hb).2, value_public same, ha.2.1, hb.2.1]
  exact ⟨rfl, same.2.2.2.2.1, public_trace a b af bf ta tb ea eb same ha hb⟩

private theorem timing : requirements.timing := by
  intro latency a b af bf ta tb ea eb same ha hb
  rw [public_trace a b af bf ta tb ea eb same ha hb]

private theorem effects : requirements.effects := by
  refine ⟨?_, ?_, ?_⟩
  · intro i member
    simp [instructions] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> exact True.intro
  · intro s marked trace _ run
    exact ⟨run.preserves.memory, run.preserves.stack⟩
  · intro _ _ _ _ run
    exact run.1.preserves

theorem verified : EqualStatement where
  reference := reference_result
  abi := abi
  memorySafety := memory_safety
  termination := termination
  concurrency := concurrency
  publicTrace := public_trace
  disclosure := disclosure
  timing := timing
  effects := effects

end Discv5.LogDistance.ARM64

theorem ARM64.discv5_log_distance.equal : Discv5.LogDistance.ARM64.EqualStatement :=
  Discv5.LogDistance.ARM64.verified
