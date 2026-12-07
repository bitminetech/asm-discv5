import Proofs.Discv5LookupDistancesARM64Scalar
import Requirements.Discv5BucketARM64

namespace Discv5.LookupDistances.ARM64

open Arm64 Discv5.Baseline

private def stepScalar (index : Nat) (s : State) : State :=
  (program 0).evalInst instructions[index]! s

private theorem scalar_indices {i : Nat} (lower : 8 ≤ i) (upper : i < 33) :
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨
    i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨
    i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 := by omega

def ScalarFrame (before after : State) : Prop :=
  after.mem = before.mem ∧ after.sp = before.sp ∧
    Discv5.Bucket.ARM64.ambient after = Discv5.Bucket.ARM64.ambient before ∧
    ∀ r : BitVec 5, r ≠ 0 → r ≠ 1 → r ≠ 9 → r ≠ 10 → r ≠ 19 → r ≠ 20 → r ≠ 21 → r ≠ 22 →
      after.regs.read r = before.regs.read r

theorem ScalarFrame.refl (s : State) : ScalarFrame s s := ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩

theorem ScalarFrame.trans {a b c : State} (ab : ScalarFrame a b) (bc : ScalarFrame b c) : ScalarFrame a c := by
  refine ⟨bc.1.trans ab.1, bc.2.1.trans ab.2.1, bc.2.2.1.trans ab.2.2.1, ?_⟩
  intro r h0 h1 h9 h10 h19 h20 h21 h22
  exact (bc.2.2.2 r h0 h1 h9 h10 h19 h20 h21 h22).trans
    (ab.2.2.2 r h0 h1 h9 h10 h19 h20 h21 h22)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem scalar_frame (s : State) {i : Nat} (lower : 8 ≤ i) (upper : i < 33) :
    ScalarFrame s (stepScalar i s) := by
  rcases scalar_indices lower upper with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ScalarFrame, stepScalar, instructions, Program.evalInst, execInstWithSvc, evalAddSub, evalLogical,
    State.advancePC, State.setPC, State.setPState, State.readReg, State.writeReg, State.writeReg64,
    RegFile.read, RegFile.write, Discv5.Bucket.ARM64.ambient, Reg.x0, Reg.x1]
  all_goals first | (split <;> simp [State.advancePC, State.setPC, Discv5.Bucket.ARM64.ambient]) | (intros; contradiction)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
private theorem scalar_step_match {base : Address} {real relative : State} {i : Nat}
    (lower : 8 ≤ i) (upper : i < 33) (site : relative.pc = BitVec.ofNat 64 (4 * i))
    (agrees : ScalarMatch base real relative) :
    ScalarMatch base (stepScalar i real) (stepScalar i relative) := by
  obtain ⟨pc, regs, flags⟩ := agrees
  rcases scalar_indices lower upper with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [site] at pc regs flags
  all_goals simp only [BitVec.toNat_ofNat, Nat.reduceMul, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv,
    liveRegisters, readsFlags, List.map_cons, List.map_nil, List.cons.injEq, and_true] at regs flags
  all_goals simp_all [ScalarMatch, stepScalar, instructions, Program.evalInst, execInstWithSvc,
    evalAddSub, evalLogical, State.setPC, State.advancePC, State.setPState,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, Reg.x0, Reg.x1,
    RegFile.read, RegFile.write, liveRegisters, readsFlags, BitVec.add_assoc]
  all_goals first | rfl | (split <;> simp_all [liveRegisters, readsFlags])

private theorem scalar_observe (s : State) {i : Nat} (lower : 8 ≤ i) (upper : i < 33) :
    observe s instructions[i]! = ⟨s.pc, none, none⟩ := by
  rcases scalar_indices lower upper with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def scalarTrace (base : Address) (path : List (Fin 40)) : List Access :=
  path.map fun i => ⟨base + BitVec.ofNat 64 (4 * i.val), none, none⟩

theorem scalar_start_match {base : Address} {real : State} {distance : Nat}
    (pc : real.pc = resume base) (input : real.readReg64 .x0 = BitVec.ofNat 64 distance) :
    ScalarMatch base real (scalarStart distance) := by
  have site : (scalarStart distance).pc.toNat / 4 = 8 := by
    rw [show (scalarStart distance).pc = 32 by rfl]
    decide
  refine ⟨pc, ?_, ?_⟩
  · rw [site]
    change [real.regs.read 0] = [((scalarStart distance).regs.read 0)]
    have value : (scalarStart distance).regs.read 0 = BitVec.ofNat 64 distance := rfl
    rw [value]
    exact congrArg (fun value => [value]) input
  · simp [site, readsFlags]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem scalar_replay {initial : State} (entry : Entry initial) {fuel : Nat}
    {real relative result : State} {path : List (Fin 40)}
    (checked : scalarRun fuel relative = some (result, path))
    (loaded : ImageLoaded initial.pc real.mem) (running : real.status = .Running)
    (agrees : ScalarMatch initial.pc real relative) :
    ∃ final, Replay initial.pc (continuation initial) real (scalarTrace initial.pc path) final ∧
      ScalarMatch initial.pc final result ∧ result.pc = 132 ∧ ScalarFrame real final ∧ path.length < fuel := by
  induction fuel generalizing real relative path with
  | zero => simp [scalarRun] at checked
  | succ fuel ih =>
    simp only [scalarRun] at checked
    by_cases terminal : relative.pc = 132
    · simp [terminal] at checked
      obtain ⟨rfl, rfl⟩ := checked
      exact ⟨real, .done _, agrees, terminal, ScalarFrame.refl real, by simp⟩
    · rw [if_neg terminal] at checked
      let index := relative.pc.toNat / 4
      change (if h : 8 ≤ index ∧ index < 33 ∧ relative.pc = BitVec.ofNat 64 (4 * index) then
          (scalarRun fuel (stepScalar index relative)).map (fun (t, trace) => (t, (⟨index, by omega⟩ : Fin 40) :: trace))
        else none) = some (result, path) at checked
      split at checked
      · rename_i site
        let i : Fin 40 := ⟨index, by omega⟩
        cases tail : scalarRun fuel (stepScalar index relative) with
        | none => simp [tail] at checked
        | some answer =>
          obtain ⟨endRelative, remaining⟩ := answer
          simp [tail] at checked
          obtain ⟨rfl, rfl⟩ := checked
          let next := stepScalar index real
          have framed : ScalarFrame real next := scalar_frame real site.1 site.2.1
          have realPc : real.pc = initial.pc + BitVec.ofNat 64 (4 * i.val) := agrees.1.trans (congrArg _ site.2.2)
          have one := retire_at (s := real) (t := next) entry i loaded running realPc (by rfl)
          have obs := (scalar_observe real site.1 site.2.1).trans (congrArg (fun pc => (⟨pc, none, none⟩ : Access)) realPc)
          change Replay initial.pc (continuation initial) real [observe real instructions[index]!] next at one
          rw [obs] at one
          have loadedNext : ImageLoaded initial.pc next.mem := framed.1.symm ▸ loaded
          have nextRunning : next.status = .Running := (congrArg State.status framed.2.2.1).trans running
          have nextAgrees := scalar_step_match site.1 site.2.1 site.2.2 agrees
          obtain ⟨final, replay, agreement, returned, frame, bound⟩ := ih tail loadedNext nextRunning nextAgrees
          exact ⟨final, one.append replay, agreement, returned, framed.trans frame, by simp; omega⟩
      · simp at checked

end Discv5.LookupDistances.ARM64
