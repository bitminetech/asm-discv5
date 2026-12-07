import Requirements.Discv5PrefixEqualARM64
import Proofs.Discv5PrefixEqualARM64Call

namespace Discv5.Requirements.PrefixEqual.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.PrefixEqual.ARM64 hiding bits

private theorem completed {initial : State} (entry : Entry initial) :
    ∃ final trace, Completed initial final trace := by
  obtain ⟨_, fetched, _, returned, _⟩ := replay initial entry.loaded entry.running
    entry.leftReadable entry.rightReadable
  exact ⟨_, _, fetched, returned⟩

private theorem post {initial final : State} {trace : List Observation}
    (entry : Entry initial) (run : Completed initial final trace) :
    trace = callTrace initial.pc (left initial) (right initial) (bits initial) ∧
      trace.length = retirementBudget initial ∧ final.regs.read 0#5 = referenceResult initial ∧
      Preserves initial final := by
  obtain ⟨expected, fetched, preserved, returned, value⟩ :=
    replay initial entry.loaded entry.running entry.leftReadable entry.rightReadable
  obtain ⟨sameTrace, sameFinal⟩ := run.1.completed_unique entry.returnOutside run.2 fetched returned
  refine ⟨sameTrace, ?_, sameFinal.symm ▸ value, sameFinal.symm ▸ preserved⟩
  rw [sameTrace]
  exact callTrace_length _ _ _ _

private theorem in_region (r : Region) (valid : r.Valid) (i : Nat) (bound : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  have addressBound : r.base.toNat + i < 2 ^ 64 := by omega
  have offsetBound : i < 2 ^ 64 := by omega
  have address : (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i := by
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt offsetBound, Nat.mod_eq_of_lt addressBound]
  change r.base.toNat ≤ _ ∧ _ < r.base.toNat + r.size
  rw [address]
  omega

private theorem permitted_read {s : State} (entry : Entry s) {address : Address}
    (observed : address ∈ (callTrace s.pc (left s) (right s) (bits s)).filterMap Prod.snd) :
    authorized s address ∧ s.mem.canRead address 1 = true := by
  rw [callTrace_reads] at observed
  obtain ⟨i, bound, h | h⟩ :
      ∃ i, i < count s ∧ (address = left s + BitVec.ofNat 64 i ∨
        address = right s + BitVec.ofNat 64 i) := by
    simpa [List.mem_flatMap, count] using observed
  · subst address
    exact ⟨.inl (in_region (leftExtent s) entry.leftExtentValid i bound), entry.leftReadable i bound⟩
  · subst address
    exact ⟨.inr (in_region (rightExtent s) entry.rightExtentValid i bound), entry.rightReadable i bound⟩

private theorem fetch_site {base : Address} {s final : State} {trace : List Observation}
    {event : Observation} (run : Replay base s trace final) (found : event ∈ trace) :
    ∃ site : Fin 20, event.1 = base + BitVec.ofNat 64 (4 * site.val) := by
  induction run with
  | done => simp at found
  | next site here _ _ _ ih =>
    rcases List.mem_cons.mp found with current | later
    · exact ⟨site, (congrArg Prod.fst current).trans here⟩
    · exact ih later

private theorem permitted_fetch {initial final : State} {trace : List Observation}
    (entry : Entry initial) (run : Completed initial final trace) {event : Observation}
    (found : event ∈ trace) :
    initial.mem.canExec event.1 4 = true ∧
      ∀ i < 4, (codeExtent initial).Contains (event.1 + BitVec.ofNat 64 i) := by
  obtain ⟨site, address⟩ := fetch_site run.1 found
  have siteBound : site.val < Discv5.Model.PrefixEqual.Image.arm64Words.length := site.isLt
  rw [address]
  refine ⟨(entry.loaded site.val siteBound).2.1, ?_⟩
  intro i bound
  have codeBound : 4 * site.val + i < (codeExtent initial).size := by
    change 4 * site.val + i < 80
    have := site.isLt
    omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact in_region (codeExtent initial) entry.codeExtentValid _ codeBound

private theorem no_hooks (base pc : Address) : (program base).externAt? pc = none := rfl

private theorem step_deterministic (base : Address) {s a b : State}
    (leftStep : Step (program base) s a) (rightStep : Step (program base) s b) :
    a = b := by
  cases leftStep <;> cases rightStep <;> simp_all [no_hooks]

private def LocalFrame (initial final : State) : Prop :=
  final.mem = initial.mem ∧ final.sp = initial.sp ∧ final.oracleIdx = initial.oracleIdx ∧
    final.trace = initial.trace

private theorem LocalFrame.refl (state : State) : LocalFrame state state :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem LocalFrame.trans {a b c : State} (first : LocalFrame a b) (second : LocalFrame b c) :
    LocalFrame a c :=
  ⟨second.1.trans first.1, second.2.1.trans first.2.1, second.2.2.1.trans first.2.2.1,
    second.2.2.2.trans first.2.2.2⟩

private theorem postindex_frame (s : State) (source destination : BitVec 5) :
    LocalFrame s (execLdr .W32 .B8 false (.gpr destination) (.PostIndex (.gpr source) 1) s) := by
  unfold execLdr
  simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Bool.not_true, Bool.false_eq_true, if_false]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem offset_frame (s : State) (source destination : BitVec 5) :
    LocalFrame s (execLdr .W32 .B8 false (.gpr destination) (.Offset (.gpr source) 0) s) := by
  unfold execLdr
  simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Bool.not_true, Bool.false_eq_true, if_false]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem pc_branch_frame (s : State) (offset : Address) (test : Bool) :
    LocalFrame s (if test then s.setPC (s.pc + offset) else s.advancePC) := by
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem setPC_frame (s : State) (pc : Address) : LocalFrame s (s.setPC pc) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem leaf_frame (base : Address) (site : Fin 20) (s : State) :
    LocalFrame s ((program base).evalInst instructions[site.val]! s) := by
  have siteForm : site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨
      site.val = 4 ∨ site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨
      site.val = 8 ∨ site.val = 9 ∨ site.val = 10 ∨ site.val = 11 ∨
      site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨ site.val = 15 ∨
      site.val = 16 ∨ site.val = 17 ∨ site.val = 18 ∨ site.val = 19 := by omega
  rcases siteForm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [congrArg (fun i => instructions[i]!) h]
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact pc_branch_frame s 28#64 (ConditionHolds .CC s.pstate)
  · exact postindex_frame s 0#5 3#5
  · exact postindex_frame s 1#5 4#5
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact setPC_frame s (s.pc + (-28#64))
  · exact pc_branch_frame s 32#64 (s.readReg64 (.gpr 2) == 0#64)
  · exact offset_frame s 0#5 3#5
  · exact offset_frame s 1#5 4#5
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact setPC_frame s (s.readReg64 (.gpr 30))

private theorem replay_native {initial s final : State} {trace : List Observation}
    (entry : Entry initial) (run : Replay initial.pc s trace final) :
    NativePrefix initial trace.length s final := by
  induction run with
  | done => exact .done _
  | next site here running fetched _ ih =>
    exact .step (fun returned => entry.returnOutside site (returned.symm.trans here))
      (.exec running fetched) ih

/-- The native small-step semantics is deterministic. Match every finite
execution prefix to the corresponding execution of the fetched replay, including
prefixes that have not returned yet. -/
private theorem prefix_in_replay {initial s final reached : State} {trace : List Observation} {steps : Nat}
    (run : Replay initial.pc s trace final) (execution : NativePrefix initial steps s reached)
    (returned : final.pc = returnPC initial) (live : final.status = .Running) :
    steps ≤ trace.length ∧ LocalFrame s reached ∧ reached.status = .Running := by
  induction run generalizing steps reached with
  | done s =>
    cases execution with
    | done => exact ⟨Nat.le_refl 0, LocalFrame.refl s, live⟩
    | step inside => exact False.elim (inside returned)
  | @next s final trace site here running fetched tail ih =>
    cases execution with
    | done => exact ⟨Nat.zero_le _, LocalFrame.refl s, running⟩
    | step inside retired suffix =>
      have same := step_deterministic initial.pc (.exec running fetched) retired
      obtain ⟨bound, kept, alive⟩ := ih (same.symm ▸ suffix) returned live
      exact ⟨Nat.succ_le_succ bound, (leaf_frame initial.pc site s).trans kept, alive⟩

private theorem prefix_info {initial reached : State} {n : Nat}
    (entry : Entry initial) (execution : NativePrefix initial n initial reached) :
    n ≤ retirementBudget initial ∧ LocalFrame initial reached ∧ reached.status = .Running := by
  obtain ⟨final, trace, run⟩ := completed entry
  obtain ⟨_, length, _, preserved⟩ := post entry run
  rw [← length]
  exact prefix_in_replay run.1 execution run.2 (preserved.running.trans entry.running)

private theorem reference_agrees {a b : State} (entry : Entry a) (agreement : LeaseAgreement a b) :
    referenceResult a = referenceResult b := by
  obtain ⟨⟨_, leftEq, rightEq, bitsEq, _⟩, memory⟩ := agreement
  have leftBytes (i : Nat) (inside : i < count a) :
      a.mem.read8 (left a + BitVec.ofNat 64 i) = b.mem.read8 (left a + BitVec.ofNat 64 i) :=
    memory _ (.inl (in_region (leftExtent a) entry.leftExtentValid i inside))
  have rightBytes (i : Nat) (inside : i < count a) :
      a.mem.read8 (right a + BitVec.ofNat 64 i) = b.mem.read8 (right a + BitVec.ofNat 64 i) :=
    memory _ (.inr (in_region (rightExtent a) entry.rightExtentValid i inside))
  have comparisons :
      ((List.range (bits a / 8)).all (fun i =>
        a.mem.read8 (left a + BitVec.ofNat 64 i) == a.mem.read8 (right a + BitVec.ofNat 64 i))) =
      ((List.range (bits a / 8)).all (fun i =>
        b.mem.read8 (left a + BitVec.ofNat 64 i) == b.mem.read8 (right a + BitVec.ofNat 64 i))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    have extent (i : Nat) (inside : i < bits a / 8) : i < count a := by
      simp only [count, Reference.prefixBytes]
      omega
    constructor
    · intro h i inside
      rw [← leftBytes i (extent i inside), ← rightBytes i (extent i inside)]
      exact h i inside
    · intro h i inside
      rw [leftBytes i (extent i inside), rightBytes i (extent i inside)]
      exact h i inside
  unfold referenceResult Reference.prefixEqual Reference.byteEqual
  rw [← leftEq, ← rightEq, ← bitsEq, comparisons]
  by_cases whole : bits a % 8 = 0
  · simp [whole]
  · have inside : bits a / 8 < count a := by simp [count, Reference.prefixBytes, whole]
    simp only [leftBytes _ inside, rightBytes _ inside]

private theorem traces_agree {a b af bf : State} {x y : List Observation}
    (leftEntry : Entry a) (rightEntry : Entry b) (samePublic : PublicEq a b)
    (leftRun : Completed a af x) (rightRun : Completed b bf y) : x = y := by
  obtain ⟨pc, l, r, n, _⟩ := samePublic
  rw [(post leftEntry leftRun).1, (post rightEntry rightRun).1, pc, l, r, n]

theorem verified : Expected where
  reference _ _ _ entry run := (post entry run).2.2.1
  abi _ _ _ entry run := by
    have preserved := (post entry run).2.2.2
    exact ⟨run.2, preserved,
      show (ambient _).sp = (ambient _).sp from congrArg State.sp preserved.ambientEq⟩
  memorySafety _ entry := by
    refine ⟨?_, ?_⟩
    · intro _ _ run
      obtain ⟨_, frame, live⟩ := prefix_info entry run
      exact ⟨frame.1, frame.2.1, live⟩
    · intro _ _ run
      refine ⟨?_, ?_, fun _ found => permitted_fetch entry run found⟩
      · rw [(post entry run).1]
        exact callTrace_reads _ _ _ _
      · rw [(post entry run).1]
        exact fun _ found => permitted_read entry found
  termination _ entry := by
    obtain ⟨final, trace, run⟩ := completed entry
    exact ⟨⟨final, trace, run, replay_native entry run.1, (post entry run).2.1⟩,
      fun _ _ execution => (prefix_info entry execution).1⟩
  concurrency _ _ _ _ _ _ leftEntry rightEntry agreement leftRun rightRun := by
    obtain ⟨_, _, leftResult, leftFrame⟩ := post leftEntry leftRun
    obtain ⟨_, _, rightResult, rightFrame⟩ := post rightEntry rightRun
    exact ⟨leftFrame.memory, rightFrame.memory,
      leftResult.trans ((reference_agrees leftEntry agreement).trans rightResult.symm)⟩
  publicTrace _ _ _ _ _ _ := traces_agree
  disclosure _ _ _ _ _ _ leftEntry rightEntry disclosed leftRun rightRun := by
    obtain ⟨_, _, leftResult, leftFrame⟩ := post leftEntry leftRun
    obtain ⟨_, _, rightResult, rightFrame⟩ := post rightEntry rightRun
    exact ⟨traces_agree leftEntry rightEntry disclosed.1 leftRun rightRun,
      leftResult.trans (disclosed.2.trans rightResult.symm), leftFrame.memory, rightFrame.memory⟩
  timing := by
    refine ⟨by decide +kernel, ?_⟩
    intro model _ _ _ _ _ _ leftEntry rightEntry samePublic leftRun rightRun
    exact congrArg (timingCost model) (traces_agree leftEntry rightEntry samePublic leftRun rightRun)
  effects _ _ _ entry run := by
    obtain ⟨_, frame, _⟩ := prefix_info entry run
    exact ⟨frame.1, frame.2.2.1, frame.2.2.2⟩

end Discv5.Requirements.PrefixEqual.ARM64

namespace ARM64.discv5_prefix_equal

theorem equal : Discv5.Requirements.PrefixEqual.ARM64.Expected :=
  Discv5.Requirements.PrefixEqual.ARM64.verified

end ARM64.discv5_prefix_equal
