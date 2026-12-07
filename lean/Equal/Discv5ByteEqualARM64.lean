import Requirements.Discv5ByteEqualARM64
import Proofs.Discv5ByteEqualARM64Replay

namespace Discv5.Requirements.ByteEqual.ARM64

open Arm64 Discv5.Baseline Discv5.Model.ByteEqual.ARM64

private theorem completed {initial : State} (entry : Entry initial) :
    ∃ final trace, Completed initial final trace := by
  obtain ⟨fetched, _, returned, _⟩ := replay initial entry.loaded entry.running
    entry.leftReadable entry.rightReadable
  exact ⟨_, _, fetched, returned⟩

private theorem post {initial final : State} {trace : List Observation}
    (entry : Entry initial) (run : Completed initial final trace) :
    trace = callTrace initial.pc (left initial) (right initial) (count initial) ∧
      trace.length = retirementBudget initial ∧ final.regs.read 0#5 = referenceResult initial ∧
      Preserves initial final :=
  completedReplay_correct initial final trace entry.loaded entry.running entry.leftReadable
    entry.rightReadable entry.returnOutside run.1 run.2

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
    (observed : address ∈ (callTrace s.pc (left s) (right s) (count s)).filterMap Prod.snd) :
    authorized s address ∧ s.mem.canRead address 1 = true := by
  obtain ⟨i, bound, h | h⟩ :=
    (callTrace_read_footprint s.pc (left s) (right s) address (count s)).mp observed
  · subst address
    exact ⟨.inl (in_region (leftExtent s) entry.leftExtentValid i bound), entry.leftReadable i bound⟩
  · subst address
    exact ⟨.inr (in_region (rightExtent s) entry.rightExtentValid i bound), entry.rightReadable i bound⟩

private theorem fetch_site {base : Address} {s final : State} {trace : List Observation}
    {event : Observation} (run : Replay base s trace final) (found : event ∈ trace) :
    ∃ site : Fin 11, event.1 = base + BitVec.ofNat 64 (4 * site.val) := by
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
  have siteBound : site.val < Discv5.Model.ByteEqual.Image.arm64Words.length := site.isLt
  rw [address]
  refine ⟨(entry.loaded site.val siteBound).2.1, ?_⟩
  intro i bound
  have codeBound : 4 * site.val + i < (codeExtent initial).size := by
    change 4 * site.val + i < 44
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

private theorem gpr_load_frame (s : State) (source destination : BitVec 5) :
    LocalFrame s (execLdr .W32 .B8 false (.gpr destination) (.PostIndex (.gpr source) 1) s) := by
  unfold execLdr
  simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Bool.not_true, Bool.false_eq_true, if_false]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem zero_branch_frame (s : State) (offset : Address) (test : Bool) :
    LocalFrame s (if test then s.setPC (s.pc + offset) else s.advancePC) := by
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem change_pc_frame (s : State) (pc : Address) : LocalFrame s (s.setPC pc) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem leaf_frame (base : Address) (site : Fin 11) (s : State) :
    LocalFrame s ((program base).evalInst instructions[site.val]! s) := by
  have siteForm : site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨
      site.val = 4 ∨ site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨
      site.val = 9 ∨ site.val = 10 := by omega
  rcases siteForm with h | h | h | h | h | h | h | h | h | h | h <;>
    rw [congrArg (fun i => instructions[i]!) h]
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact zero_branch_frame s 28#64 (s.readReg64 (.gpr 2) == 0#64)
  · exact gpr_load_frame s 0#5 3#5
  · exact gpr_load_frame s 1#5 5#5
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact change_pc_frame s (s.pc + (-24#64))
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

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
  exact prefix_in_replay run.1 execution run.2 (preserved.status.trans entry.running)

private theorem reference_agrees {a b : State} (entry : Entry a) (agreement : LeaseAgreement a b) :
    referenceResult a = referenceResult b := by
  obtain ⟨⟨_, leftEq, rightEq, countEq, _⟩, memory⟩ := agreement
  have leftBytes (i : Nat) (inside : i < count a) :
      a.mem.read8 (left a + BitVec.ofNat 64 i) = b.mem.read8 (left a + BitVec.ofNat 64 i) :=
    memory _ (.inl (in_region (leftExtent a) entry.leftExtentValid i inside))
  have rightBytes (i : Nat) (inside : i < count a) :
      a.mem.read8 (right a + BitVec.ofNat 64 i) = b.mem.read8 (right a + BitVec.ofNat 64 i) :=
    memory _ (.inr (in_region (rightExtent a) entry.rightExtentValid i inside))
  have comparisons :
      ((List.range (count a)).all (fun i =>
        a.mem.read8 (left a + BitVec.ofNat 64 i) == a.mem.read8 (right a + BitVec.ofNat 64 i))) =
      ((List.range (count a)).all (fun i =>
        b.mem.read8 (left a + BitVec.ofNat 64 i) == b.mem.read8 (right a + BitVec.ofNat 64 i))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro h i inside
      rw [← leftBytes i inside, ← rightBytes i inside]
      exact h i inside
    · intro h i inside
      rw [leftBytes i inside, rightBytes i inside]
      exact h i inside
  unfold referenceResult Reference.byteEqual
  rw [← leftEq, ← rightEq, ← countEq, comparisons]

private theorem traces_agree {a b af bf : State} {x y : List Observation}
    (leftEntry : Entry a) (rightEntry : Entry b) (samePublic : PublicEq a b)
    (leftRun : Completed a af x) (rightRun : Completed b bf y) : x = y := by
  obtain ⟨pc, l, r, n, _⟩ := samePublic
  rw [(post leftEntry leftRun).1, (post rightEntry rightRun).1, pc, l, r, n]

theorem verified : Expected where
  reference _ _ _ entry run := (post entry run).2.2.1
  abi _ _ _ entry run := by
    have preserved := (post entry run).2.2.2
    exact ⟨run.2, preserved, preserved.stack⟩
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

end Discv5.Requirements.ByteEqual.ARM64

namespace ARM64.discv5_equal

theorem equal : Discv5.Requirements.ByteEqual.ARM64.Expected :=
  Discv5.Requirements.ByteEqual.ARM64.verified

end ARM64.discv5_equal
