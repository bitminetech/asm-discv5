import Requirements.Discv5LoadBEARM64
import Proofs.Discv5LoadBEARM64

namespace Discv5.LoadBE.ARM64

open Arm64 Discv5.Baseline

private theorem address_in_region {r : Region} (valid : r.Valid) (i : Nat) (hi : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2 ^ 64 by omega)]
  omega

private theorem loop_fetch_offset {base pointer : Address} {n : Nat} {a : Access}
    (member : a ∈ loopTrace base pointer n) :
    ∃ k : Fin 8, a.1 = base + BitVec.ofNat 64 (4 * k.val) := by
  induction n generalizing pointer with
  | zero =>
    simp only [loopTrace, returnTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
  | succ n ih =>
    rw [loopTrace, List.mem_append] at member
    rcases member with round | tail
    · simp only [roundTrace, List.mem_cons, List.not_mem_nil, or_false] at round
      rcases round with rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    · exact ih tail

private theorem call_fetch_offset {base pointer : Address} {n : Nat} {a : Access}
    (member : a ∈ callTrace base pointer n) :
    ∃ k : Fin 8, a.1 = base + BitVec.ofNat 64 (4 * k.val) := by
  simp only [callTrace, List.mem_cons] at member
  rcases member with rfl | tail
  · exact ⟨0, by simp⟩
  · exact loop_fetch_offset tail

private theorem call_granted {initial : State} {n : Nat} (entry : Entry initial n) {a : Access}
    (member : a ∈ callTrace initial.pc (initial.readReg64 (.gpr 0#5)) n) : Granted initial n a := by
  obtain ⟨k, addr⟩ := call_fetch_offset member
  refine ⟨?_, addr ▸ (entry.image k).2.1, ?_⟩
  · intro j hj
    rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact address_in_region (r := code initial) entry.codeExtent (4 * k.val + j)
      (show 4 * k.val + j < 32 from by omega)
  · intro address reads
    have observed : address ∈
        (callTrace initial.pc (initial.readReg64 (.gpr 0#5)) n).filterMap Prod.snd :=
      List.mem_filterMap.mpr ⟨a, member, reads⟩
    rw [callTrace_reads] at observed
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp observed
    exact ⟨address_in_region (r := borrowed initial n) entry.inputExtent i (List.mem_range.mp hi),
      entry.readable i (List.mem_range.mp hi)⟩

private theorem ObservedStep.pc_eq {p : Program} {s t : State} {event : Access}
    (step : ObservedStep p s t event) : event.1 = s.pc := by
  cases step
  rfl

private theorem ObservedStep.coincide {base : Address} {s a b : State} {x y : Access}
    (left : ObservedStep (program base) s a x) (right : ObservedStep (program base) s b y) :
    a = b ∧ x = y := by
  cases left with
  | exec _ fetchLeft _ _ =>
    cases right with
    | exec _ fetchRight _ _ =>
      cases Option.some.inj (fetchLeft.symm.trans fetchRight)
      exact ⟨rfl, rfl⟩

private theorem replay_until_unique {base stop : Address} {initial a b : State} {xs ys : List Access}
    (head : Retires (program base) xs initial a) (other : Retires (program base) ys initial b)
    (leftReturned : a.pc = stop) (rightReturned : b.pc = stop)
    (leftInside : ∀ x ∈ xs, x.1 ≠ stop) (rightInside : ∀ y ∈ ys, y.1 ≠ stop) :
    a = b ∧ xs = ys := by
  induction head generalizing b ys with
  | done =>
    cases other with
    | done => exact ⟨rfl, rfl⟩
    | next step _ =>
      exact False.elim (rightInside _ List.mem_cons_self (step.pc_eq.trans leftReturned))
  | next step tail ih =>
    cases other with
    | done =>
      exact False.elim (leftInside _ List.mem_cons_self (step.pc_eq.trans rightReturned))
    | next otherStep otherTail =>
      obtain ⟨rfl, rfl⟩ := step.coincide otherStep
      obtain ⟨rfl, rfl⟩ := ih otherTail leftReturned rightReturned
        (fun x hx => leftInside x (List.mem_cons_of_mem _ hx))
        (fun y hy => rightInside y (List.mem_cons_of_mem _ hy))
      exact ⟨rfl, rfl⟩

private theorem complete_unique {s a b : State} {xs ys : List Access}
    (ha : Completed s a xs) (hb : Completed s b ys) : a = b ∧ xs = ys :=
  replay_until_unique ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2

private theorem first_return {p : Program} {s t : State} {xs : List Access} {stop : Address}
    (run : Retires p xs s t) (returned : t.pc = stop) (inside : ∀ a ∈ xs, a.1 ≠ stop) :
    StepsUntil p (fun u => u.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next step tail ih =>
    refine .step ?_ step.toStep (ih returned (fun a ha => inside a (List.mem_cons_of_mem _ ha)))
    exact fun eq => inside _ List.mem_cons_self (step.pc_eq.trans eq)

private theorem raw_until_unique {base stop : Address} {s a b : State}
    (left : StepsUntil (program base) (fun u => u.pc = stop) s a)
    (right : StepsUntil (program base) (fun u => u.pc = stop) s b)
    (leftReturns : a.pc = stop) (rightReturns : b.pc = stop) : a = b := by
  induction left generalizing b with
  | refl _ =>
    cases right with
    | refl => rfl
    | step notReturn _ _ => exact False.elim (notReturn leftReturns)
  | step notReturn step rest ih =>
    cases right with
    | refl _ => exact False.elim (notReturn rightReturns)
    | step _ otherStep otherRest =>
      cases step_deterministic base step otherStep
      exact ih otherRest leftReturns rightReturns

private theorem transfer_memory {p : Program} {s t : State} {trace : List Access}
    (run : Retires p trace s t) : t.mem = s.mem ∧ t.sp = s.sp := by
  induction run with
  | done => exact ⟨rfl, rfl⟩
  | next step tail ih =>
    exact ⟨ih.1.trans step.sameMemoryAndStack.1, ih.2.trans step.sameMemoryAndStack.2⟩

private theorem usable_replay {s : State} {n : Nat} (entry : Entry s n) :
    ∃ final, Completed s final (callTrace s.pc (s.readReg64 (.gpr 0#5)) n) ∧
      (final.readReg64 (.gpr 0#5)).toNat = reference (payload s n) ∧
      Preserves s final ∧ ScratchResult s final (payload s n) := by
  obtain ⟨final, run, link, value, preserved, scratch⟩ :=
    replay_with_scratch s n entry.size entry.image entry.running entry.count entry.readable
  refine ⟨final, ⟨run, link, ?_⟩, value, preserved, scratch⟩
  intro a member eq
  have here : (code s).Contains a.1 := by simpa using (call_granted entry member).1 0 (by decide)
  exact entry.returnsOutside (eq ▸ here)

private theorem replay_facts {s : State} {n : Nat} {final : State} {trace : List Access}
    (entry : Entry s n) (completed : Completed s final trace) :
    trace = callTrace s.pc (s.readReg64 (.gpr 0#5)) n ∧
      (final.readReg64 (.gpr 0#5)).toNat = reference (payload s n) ∧
      Preserves s final ∧ ScratchResult s final (payload s n) := by
  obtain ⟨expected, expectedRun, value, preserved, scratch⟩ := usable_replay entry
  obtain ⟨rfl, rfl⟩ := complete_unique completed expectedRun
  exact ⟨rfl, value, preserved, scratch⟩

private theorem same_permission_range {m other : Memory} (permission : Option Perm → Bool)
    (base : Address) (n : Nat)
    (stable : ∀ i < n, other.cells (base + BitVec.ofNat 64 i) = m.cells (base + BitVec.ofNat 64 i)) :
    other.allPerm permission base n = m.allPerm permission base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    have first : other.cells base = m.cells base := by simpa using stable 0 (by omega)
    have tail := ih (base + 1#64) (by
      intro i hi
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using stable (1 + i) (by omega))
    simp only [Memory.allPerm, Memory.perm, first, tail]

private theorem stable_image {s : State} {n : Nat} {other : Memory}
    (entry : Entry s n) (stable : StableLoan s n other) : ImageLoaded s.pc other := by
  intro k
  let address := s.pc + BitVec.ofNat 64 (4 * k.val)
  obtain ⟨aligned, executable, identity⟩ := entry.image k
  have cells : ∀ i < 4, other.cells (address + BitVec.ofNat 64 i) =
      s.mem.cells (address + BitVec.ofNat 64 i) := by
    intro i hi
    apply stable
    left
    dsimp only [address]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact address_in_region (r := code s) entry.codeExtent (4 * k.val + i)
      (show 4 * k.val + i < 32 from by omega)
  have h0 : other.cells address = s.mem.cells address := by simpa using cells 0 (by decide)
  have h1 := cells 1 (by decide)
  have h2 := cells 2 (by decide)
  have h3 := cells 3 (by decide)
  refine ⟨aligned, (same_permission_range (·.x) address 4 cells).trans executable, ?_⟩
  have sameWord : other.read32 address = s.mem.read32 address := by
    simp [Memory.read32, Memory.read8, h0, h1, h2, h3]
  exact sameWord.trans identity

private theorem stable_readable {s : State} {n : Nat} {other : Memory}
    (entry : Entry s n) (stable : StableLoan s n other) :
    Readable other (s.readReg64 (.gpr 0#5)) n := by
  intro i hi
  let address := s.readReg64 (.gpr 0#5) + BitVec.ofNat 64 i
  have cell : other.cells address = s.mem.cells address :=
    stable address (.inr (address_in_region (r := borrowed s n) entry.inputExtent i hi))
  change other.canRead address 1 = true
  have sameRead : other.canRead address 1 = s.mem.canRead address 1 := by
    simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, cell]
  exact sameRead.trans (entry.readable i hi)

private theorem bytes_from_stable_cells {memory other : Memory} {pointer : Address} {n : Nat}
    (stable : ∀ i < n, other.cells (pointer + BitVec.ofNat 64 i) =
      memory.cells (pointer + BitVec.ofNat 64 i)) :
    inputBytes other pointer n = inputBytes memory pointer n := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih =>
    have first : other.cells pointer = memory.cells pointer := by
      simpa using stable 0 (by omega)
    have tail := ih (pointer := pointer + 1#64) (by
      intro i hi
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using stable (1 + i) (by omega))
    simp [inputBytes, Memory.read8, first, tail]

private theorem replay_under_peer_changes {s final : State} {n : Nat} {other : Memory}
    {trace : List Access} (entry : Entry s n) (stable : StableLoan s n other)
    (returnExec : other.canExec (continuation s) 4 = true) (run : Completed s final trace) :
    ∃ otherFinal, Completed {s with mem := other} otherFinal trace ∧
      otherFinal.readReg64 (.gpr 0#5) = final.readReg64 (.gpr 0#5) ∧
      otherFinal.mem = other := by
  let changed := {s with mem := other}
  have newImage := stable_image entry stable
  have newReadable := stable_readable entry stable
  have changedEntry : Entry changed n :=
    ⟨⟨entry.running, entry.size, entry.count, newImage, entry.codeExtent,
      entry.inputExtent, newReadable, entry.stackAligned, entry.linkAligned⟩,
      entry.returnsOutside, returnExec⟩
  have samePayload : payload changed n = payload s n :=
    bytes_from_stable_cells (fun i hi =>
      stable _ (.inr (address_in_region (r := borrowed s n) entry.inputExtent i hi)))
  obtain ⟨otherFinal, otherRun, otherValue, otherPreserves, _⟩ := usable_replay changedEntry
  obtain ⟨traceEq, value, _, _⟩ := replay_facts entry run
  rw [traceEq]
  refine ⟨otherFinal, otherRun, BitVec.eq_of_toNat_eq ?_, otherPreserves.memory⟩
  exact otherValue.trans ((congrArg reference samePayload).trans value.symm)

private theorem trace_public {a b af bf : State} {n : Nat} {ta tb : List Access}
    (ea : Entry a n) (eb : Entry b n) (same : SamePublic a b)
    (ha : Completed a af ta) (hb : Completed b bf tb) : ta = tb := by
  rw [(replay_facts ea ha).1, (replay_facts eb hb).1, same.1, same.2.1]

private theorem lastByte_irrelevant {left right : BitVec 64} {bytes : List UInt8}
    (nonempty : bytes ≠ []) : lastByte left bytes = lastByte right bytes := by
  cases bytes with
  | nil => contradiction
  | cons => rfl

private theorem inputBytes_empty_iff (memory : Memory) (pointer : Address) (n : Nat) :
    inputBytes memory pointer n = [] ↔ n = 0 := by
  cases n <;> simp [inputBytes]

private theorem model_reference : requirements.reference := by
  intro initial n final trace entry run
  obtain ⟨_, value, _, scratch⟩ := replay_facts entry run
  exact ⟨value, scratch⟩

private theorem model_abi : requirements.abi := by
  intro initial n final trace entry run
  have preserves := (replay_facts entry run).2.2.1
  have status := congrArg State.status preserves.ambientEq
  exact ⟨run.2.1, preserves.stack, status.trans entry.running, preserves⟩

private theorem model_memory : requirements.memorySafety := by
  intro initial n final trace entry run
  rw [(replay_facts entry run).1]
  exact ⟨fun _ => call_granted entry, (transfer_memory run.1).1⟩

private theorem model_termination : requirements.termination := by
  intro initial n entry
  obtain ⟨final, complete, _, _, _⟩ := usable_replay entry
  have size := entry.size
  have raw := first_return complete.1 complete.2.1 complete.2.2
  have length := callTrace_length initial.pc (initial.readReg64 (.gpr 0#5)) n
  refine ⟨final, _, complete, length, ?_, raw, fun _ other returns => raw_until_unique other raw returns complete.2.1⟩
  omega

private theorem model_concurrency : requirements.concurrency := by
  constructor
  · intro initial n final trace writes entry run peer a ha
    have granted := (model_memory initial n final trace entry run).1 a ha
    exact ⟨fun k hk written => (peer _ written).1 (granted.1 k hk),
      fun addr reads written => (peer _ written).2 ((granted.2.2 addr reads).1)⟩
  · intro initial n other final trace entry stable returnExec run
    exact replay_under_peer_changes entry stable returnExec run

private theorem model_disclosure : requirements.disclosure := by
  intro a b n af bf ta tb ea eb same contents ra rb
  obtain ⟨valueA, scratchA⟩ := model_reference a n af ta ea ra
  obtain ⟨valueB, scratchB⟩ := model_reference b n bf tb eb rb
  have x0 : af.readReg64 (.gpr 0#5) = bf.readReg64 (.gpr 0#5) :=
    BitVec.eq_of_toNat_eq (valueA.trans ((congrArg reference contents).trans valueB.symm))
  refine ⟨x0, scratchA.count.trans scratchB.count.symm,
    scratchA.accumulator.trans (x0.trans scratchB.accumulator.symm), ?_,
    ra.2.1.trans (same.2.2.2.trans rb.2.1.symm), trace_public ea eb same ra rb⟩
  split
  · rename_i zero
    have emptyA := (inputBytes_empty_iff a.mem (a.readReg64 (.gpr 0#5)) n).2 zero
    have emptyB := (inputBytes_empty_iff b.mem (b.readReg64 (.gpr 0#5)) n).2 zero
    exact ⟨scratchA.octet.trans (congrArg _ emptyA), scratchB.octet.trans (congrArg _ emptyB)⟩
  · rename_i nonzero
    have nonempty : payload b n ≠ [] := fun empty =>
      nonzero ((inputBytes_empty_iff b.mem (b.readReg64 (.gpr 0#5)) n).1 empty)
    rw [scratchA.octet, scratchB.octet, contents]
    exact lastByte_irrelevant nonempty

private theorem model_timing : requirements.timing := by
  intro latency a b n af bf ta tb ea eb same ra rb
  rw [trace_public ea eb same ra rb]

private theorem model_effects : requirements.effects := by
  refine ⟨?_, ?_, ?_⟩
  · intro i member
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · intro initial n final trace middle headTrace _ _ intermediate
    exact transfer_memory intermediate
  · intro initial n final trace entry run
    exact (replay_facts entry run).2.2.1

end Discv5.LoadBE.ARM64

namespace ARM64.discv5_load_be

/-- Baseline safety, functional correctness and architectural trace guarantees for the loaded leaf. -/
theorem equal : Discv5.LoadBE.ARM64.EqualStatement := by
  open Discv5.LoadBE.ARM64 in
  exact ⟨model_reference, model_abi, model_memory, model_termination, model_concurrency,
    fun _ _ _ _ _ _ _ => trace_public, model_disclosure, model_timing, model_effects⟩

end ARM64.discv5_load_be
