import Proofs.Discv5CloserARM64
import Proofs.Discv5CloserEthLib

namespace Discv5.Model.Closer.ARM64

open Arm64 Discv5.Baseline
open Discv5.Reference.Closer (xor_right_inj)

inductive FramedReplay (base : Address) : State → List Observation → State → Prop where
  | done (s : State) : FramedReplay base s [] s
  | next {s t final : State} {event : Observation} {tail : List Observation}
      (step : Replay base s [event] t) (frame : Preserves s t)
      (rest : FramedReplay base t tail final) : FramedReplay base s (event :: tail) final

theorem FramedReplay.trans {base : Address} {a b c : State} {first second : List Observation}
    (head : FramedReplay base a first b) (tail : FramedReplay base b second c) :
    FramedReplay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next step frame _ ih => exact .next step frame (ih tail)

theorem FramedReplay.raw {base : Address} {a b : State} {trace : List Observation}
    (run : FramedReplay base a trace b) : Replay base a trace b := by
  induction run with
  | done => exact .done _
  | next step _ _ ih => exact step.trans ih

theorem FramedReplay.kept {base : Address} {a b : State} {trace : List Observation}
    (run : FramedReplay base a trace b) : Preserves a b := by
  induction run with
  | done => exact .refl _
  | next _ frame _ ih => exact frame.trans ih

private theorem at_site {base : Address} {s t : State} {event : Observation}
    (site : Fin 17) (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (here : s.pc = sitePC base site)
    (observation : observe instructions[site.val]! s = event)
    (frame : Preserves s t) (effect : (program base).evalInst instructions[site.val]! s = t) :
    FramedReplay base s [event] t := by
  have step := replay_at site image live here effect
  rw [observation] at step
  exact .next step frame (.done _)

private theorem write_same (s : State) (reg : BitVec 5) (value pc : Address) (stored : reg ≠ 31#5) :
    (writeAt s reg value pc).readReg64 (.gpr reg) = value := by
  simp [writeAt, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, stored]

private theorem write_other (s : State) (reg other : BitVec 5) (value pc : Address)
    (distinct : other ≠ reg) :
    (writeAt s reg value pc).readReg64 (.gpr other) = s.readReg64 (.gpr other) := by
  by_cases stored : reg = 31#5 <;>
    simp [writeAt, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      distinct, stored]

private theorem setup_run {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (here : s.pc = base) :
    FramedReplay base s [(base, none)] (writeAt s 3 0 (base + 4)) := by
  have frame : Preserves s (writeAt s 3 0 (base + 4)) := preserves_write _ _ _ _ (by simp [clobbered])
  refine at_site 0 image live (by simpa [sitePC] using here) ?_ frame ?_
  · change (s.pc, none) = _
    rw [here]
  · change execInstWithSvc noSyscalls (.moveWide .W64 .MOVZ (.gpr 3) 0 0) s = _
    change (s.writeReg64 (.gpr 3) 0).advancePC = writeAt s 3 0 (base + 4)
    change writeAt s 3 0 (s.pc + 4) = _
    rw [here]

structure Scanned (s t : State) (base a b target : Address) (i : Nat) : Prop where
  readA : t.readReg64 (.gpr 0) = a
  readB : t.readReg64 (.gpr 1) = b
  readTarget : t.readReg64 (.gpr 2) = target
  counter : t.readReg64 (.gpr 3) = offset i
  flags : t.pstate = compareFlags (word s.mem a i ^^^ word s.mem target i)
    (word s.mem b i ^^^ word s.mem target i)
  pc : t.pc = if word s.mem a i = word s.mem b i then base + 40 else base + 60

private theorem scan_run {base a b target : Address} {s : State} {i : Nat}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (pc : s.pc = base + 4)
    (lhs : s.readReg64 (.gpr 0) = a) (rhs : s.readReg64 (.gpr 1) = b)
    (key : s.readReg64 (.gpr 2) = target) (index : s.readReg64 (.gpr 3) = offset i)
    (leaseA : s.mem.canRead (a + offset i) 8 = true)
    (leaseB : s.mem.canRead (b + offset i) 8 = true)
    (leaseTarget : s.mem.canRead (target + offset i) 8 = true) :
    ∃ t, FramedReplay base s (scanTrace base a b target i) t ∧ Scanned s t base a b target i := by
  let x := s.mem.read64 (a + offset i)
  let y := s.mem.read64 (b + offset i)
  let m := s.mem.read64 (target + offset i)
  let x' := word s.mem a i ^^^ word s.mem target i
  let y' := word s.mem b i ^^^ word s.mem target i
  let p := compareFlags x' y'
  let s1 := writeAt s 4 x (base + 8)
  let s2 := writeAt s1 5 y (base + 12)
  let s3 := writeAt s2 6 m (base + 16)
  let s4 := writeAt s3 4 (x ^^^ m) (base + 20)
  let s5 := writeAt s4 5 (y ^^^ m) (base + 24)
  let s6 := writeAt s5 4 x' (base + 28)
  let s7 := writeAt s6 5 y' (base + 32)
  let s8 := (s7.setPState p).setPC (base + 36)
  let final := s8.setPC (if word s.mem a i = word s.mem b i then base + 40 else base + 60)
  have f1 : Preserves s s1 := preserves_write _ _ _ _ (by simp [clobbered])
  have f2 : Preserves s1 s2 := preserves_write _ _ _ _ (by simp [clobbered])
  have f3 : Preserves s2 s3 := preserves_write _ _ _ _ (by simp [clobbered])
  have f4 : Preserves s3 s4 := preserves_write _ _ _ _ (by simp [clobbered])
  have f5 : Preserves s4 s5 := preserves_write _ _ _ _ (by simp [clobbered])
  have f6 : Preserves s5 s6 := preserves_write _ _ _ _ (by simp [clobbered])
  have f7 : Preserves s6 s7 := preserves_write _ _ _ _ (by simp [clobbered])
  have f8 : Preserves s7 s8 := preserves_flags _ _ _
  have f9 : Preserves s8 final := preserves_pc _ _
  have lhs1 := load_effect s 0 4 a (offset i) lhs index leaseA
  have r1 : FramedReplay base s [(base + 4, some (a + offset i, 8))] s1 := by
    refine at_site 1 image live pc ?_ f1 ?_
    · exact lhs1.2.trans (by rw [pc])
    · exact lhs1.1.trans (by simp [s1, x, pc, BitVec.add_assoc])
  have rhs1 : s1.readReg64 (.gpr 1) = b := (write_other _ _ _ _ _ (by decide)).trans rhs
  have index1 : s1.readReg64 (.gpr 3) = offset i := (write_other _ _ _ _ _ (by decide)).trans index
  have rhs2 := load_effect s1 1 5 b (offset i) rhs1 index1 (f1.memory.symm ▸ leaseB)
  have r2 : FramedReplay base s1 [(base + 8, some (b + offset i, 8))] s2 := by
    refine at_site 2 (f1.memory.symm ▸ image) (f1.live.trans live) rfl rhs2.2 f2 ?_
    refine rhs2.1.trans ?_
    change writeAt s1 5 (s1.mem.read64 (b + offset i)) ((base + 8#64) + 4#64) =
      writeAt s1 5 y (base + 12)
    rw [f1.memory, BitVec.add_assoc]
    rfl
  have key2 : s2.readReg64 (.gpr 2) = target :=
    (write_other _ _ _ _ _ (by decide)).trans ((write_other _ _ _ _ _ (by decide)).trans key)
  have index2 : s2.readReg64 (.gpr 3) = offset i := (write_other _ _ _ _ _ (by decide)).trans index1
  have frame2 := f1.trans f2
  have key3 := load_effect s2 2 6 target (offset i) key2 index2 (frame2.memory.symm ▸ leaseTarget)
  have r3 : FramedReplay base s2 [(base + 12, some (target + offset i, 8))] s3 := by
    refine at_site 3 (frame2.memory.symm ▸ image) (frame2.live.trans live) rfl key3.2 f3 ?_
    refine key3.1.trans ?_
    change writeAt s2 6 (s2.mem.read64 (target + offset i)) ((base + 12#64) + 4#64) =
      writeAt s2 6 m (base + 16)
    rw [frame2.memory, BitVec.add_assoc]
    rfl
  have frame3 := frame2.trans f3
  have r4 : FramedReplay base s3 [(base + 16, none)] s4 := by
    refine at_site 4 (frame3.memory.symm ▸ image) (frame3.live.trans live) rfl rfl f4 ?_
    change execInstWithSvc noSyscalls (.logicalShift .W64 .EOR (.gpr 4) (.gpr 4) (.gpr 6) .LSL 0) s3 = _
    simp [execInstWithSvc, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
      State.advancePC, writeAt, s4, s3, s2, s1, State.readReg64, State.setPC, State.writeReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc]
  have frame4 := frame3.trans f4
  have r5 : FramedReplay base s4 [(base + 20, none)] s5 := by
    refine at_site 5 (frame4.memory.symm ▸ image) (frame4.live.trans live) rfl rfl f5 ?_
    change execInstWithSvc noSyscalls (.logicalShift .W64 .EOR (.gpr 5) (.gpr 5) (.gpr 6) .LSL 0) s4 = _
    simp [execInstWithSvc, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
      State.advancePC, writeAt, s5, s4, s3, s2, State.readReg64, State.setPC, State.writeReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc]
  have frame5 := frame4.trans f5
  have r6 : FramedReplay base s5 [(base + 24, none)] s6 := by
    refine at_site 6 (frame5.memory.symm ▸ image) (frame5.live.trans live) rfl rfl f6 ?_
    change execInstWithSvc noSyscalls (.dataProc1 .W64 .REV (.gpr 4) (.gpr 4)) s5 = _
    simp [execInstWithSvc, State.readReg, State.writeReg, State.advancePC,
      State.setPC, writeAt, s6, s5, s4, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      BitVec.add_assoc, x', word, x, m, rev_xor]
  have frame6 := frame5.trans f6
  have r7 : FramedReplay base s6 [(base + 28, none)] s7 := by
    refine at_site 7 (frame6.memory.symm ▸ image) (frame6.live.trans live) rfl rfl f7 ?_
    change execInstWithSvc noSyscalls (.dataProc1 .W64 .REV (.gpr 5) (.gpr 5)) s6 = _
    simp [execInstWithSvc, State.readReg, State.writeReg, State.advancePC,
      State.setPC, writeAt, s7, s6, s5, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      BitVec.add_assoc, y', word, y, m, rev_xor]
  have frame7 := frame6.trans f7
  have r8 : FramedReplay base s7 [(base + 32, none)] s8 := by
    refine at_site 8 (frame7.memory.symm ▸ image) (frame7.live.trans live) rfl rfl f8 ?_
    change execInstWithSvc noSyscalls (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 5) .LSL 0) s7 = _
    simp [execInstWithSvc, evalAddSub, shiftVal, shift64, s8, s7, s6, writeAt,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setPC, State.advancePC,
      State.setPState, RegFile.read, RegFile.write, BitVec.add_assoc, p, compareFlags]
  have frame8 := frame7.trans f8
  have compare : s8.pstate.z = decide (word s.mem a i = word s.mem b i) := by
    change (compareFlags x' y').z = _
    dsimp only [x', y']
    rw [compare_zero]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using
      xor_right_inj (word s.mem a i) (word s.mem b i) (word s.mem target i)
  have r9 : FramedReplay base s8 [(base + 36, none)] final := by
    refine at_site 9 (frame8.memory.symm ▸ image) (frame8.live.trans live) rfl rfl f9 ?_
    change (if !s8.pstate.z then s8.setPC (s8.pc + 24#64) else s8.advancePC) = final
    rw [compare]
    by_cases eq : word s.mem a i = word s.mem b i
    · simp only [eq, decide_true, Bool.not_true, Bool.false_eq_true, if_false, final, if_true]
      change s8.setPC (base + 36#64 + 4#64) = s8.setPC (base + 40)
      rw [BitVec.add_assoc]
      rfl
    · simp only [eq, decide_false, Bool.not_false, if_true, final, if_false]
      change s8.setPC (base + 36#64 + 24#64) = s8.setPC (base + 60)
      rw [BitVec.add_assoc]
      rfl
  refine ⟨final, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans (r7.trans
    (r8.trans r9))))))), ?_⟩
  exact ⟨lhs, rhs, key, index, rfl, rfl⟩

private theorem offset_next (i : Nat) : offset (i + 1) = offset i + 8#64 := by
  unfold offset
  rw [Nat.mul_succ, BitVec.ofNat_add]

private theorem advance_run {base : Address} {s : State} {i : Nat}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (pc : s.pc = base + 40)
    (index : s.readReg64 (.gpr 3) = offset i) (within : i < 4) :
    ∃ t, FramedReplay base s (advanceTrace base) t ∧
      t.readReg64 (.gpr 3) = offset (i + 1) ∧ t.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
      t.pc = if i + 1 < 4 then base + 4 else base + 52 := by
  let count := offset (i + 1)
  let one := writeAt s 3 count (base + 44)
  let two := (one.setPState (compareFlags count 32#64)).setPC (base + 48)
  let three := two.setPC (if i + 1 < 4 then base + 4 else base + 52)
  have f1 : Preserves s one := preserves_write _ _ _ _ (by simp [clobbered])
  have f2 : Preserves one two := preserves_flags _ _ _
  have r1 : FramedReplay base s [(base + 40, none)] one := by
    refine at_site 10 image live pc ?_ f1 ?_
    · change (s.pc, none) = _
      rw [pc]
    · change (s.writeReg64 (.gpr 3)
        (AddWithCarry64 (s.readReg64 (.gpr 3)) 8#64 false).1).advancePC = _
      have sum : (AddWithCarry64 (s.readReg64 (.gpr 3)) 8#64 false).1 = count := by
        change (evalAddSub .W64 .ADD (s.readReg64 (.gpr 3)) 8#64 none).1 = count
        exact by rw [add_exact, index]; exact (offset_next i).symm
      rw [sum]
      change writeAt s 3 count (s.pc + 4#64) = writeAt s 3 count (base + 44)
      rw [pc, BitVec.add_assoc]
      rfl
  have r2 : FramedReplay base one [(base + 44, none)] two := by
    refine at_site 11 (f1.memory.symm ▸ image) (f1.live.trans live) rfl rfl f2 ?_
    change (one.setPState (compareFlags (one.readReg64 (.gpr 3)) 32#64)).advancePC = _
    have counter : one.readReg64 (.gpr 3) = count := write_same _ _ _ _ (by decide)
    rw [counter]
    change (one.setPState (compareFlags count 32#64)).setPC (base + 44#64 + 4#64) =
      (one.setPState (compareFlags count 32#64)).setPC (base + 48)
    rw [BitVec.add_assoc]
    rfl
  have arithmetic : count.toNat = 8 * (i + 1) := by
    change (BitVec.ofNat 64 (8 * (i + 1))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have carry : two.pstate.c = decide (4 ≤ i + 1) := by
    change (compareFlags count 32#64).c = _
    rw [compare_carry, arithmetic]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat]
    omega
  have frame := f1.trans f2
  have r3 : FramedReplay base two [(base + 48, none)] three := by
    refine at_site 12 (frame.memory.symm ▸ image) (frame.live.trans live) rfl rfl
      (preserves_pc _ _) ?_
    change (if !two.pstate.c then two.setPC (two.pc + (-44#64)) else two.advancePC) = three
    rw [carry]
    by_cases below : i + 1 < 4
    · have notGe : ¬ 4 ≤ i + 1 := by omega
      simp only [notGe, decide_false, Bool.not_false, if_true, three, below]
      change two.setPC (base + 48#64 + (-44#64)) = two.setPC (base + 4)
      rw [BitVec.add_assoc]
      rfl
    · have ge : 4 ≤ i + 1 := by omega
      simp only [ge, decide_true, Bool.not_true, Bool.false_eq_true, if_false, three, below]
      change two.setPC (base + 48#64 + 4#64) = two.setPC (base + 52)
      rw [BitVec.add_assoc]
      rfl
  exact ⟨three, r1.trans (r2.trans r3), write_same s 3 count (base + 44) (by decide), rfl, rfl⟩

private theorem return_run {base : Address} {first last : Fin 17} {s : State} {value : Address}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (here : s.pc = sitePC base first) (lastRet : instructions[last.val]! = .ret (.gpr 30))
    (finish : (program base).evalInst instructions[first.val]! s =
      writeAt s 0 value (sitePC base last))
    (observed : observe instructions[first.val]! s = (sitePC base first, none)) :
    ∃ t, FramedReplay base s [(sitePC base first, none), (sitePC base last, none)] t ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.readReg64 (.gpr 0) = value := by
  let result := writeAt s 0 value (sitePC base last)
  let final := result.setPC (s.readReg64 (.gpr 30))
  have frame : Preserves s result := preserves_write _ _ _ _ (by simp [clobbered])
  have step := at_site first image live here observed frame finish
  have leave : FramedReplay base result [(sitePC base last, none)] final := by
    refine at_site last (frame.memory.symm ▸ image) (frame.live.trans live) rfl ?_
      (preserves_pc _ _) ?_
    · rw [lastRet]
      rfl
    · rw [lastRet]
      change result.setPC (result.readReg64 (.gpr 30)) = _
      unfold final
      rw [show result.readReg64 (.gpr 30) = s.readReg64 (.gpr 30) from write_other _ _ _ _ _ (by decide)]
  exact ⟨final, step.trans leave, rfl, write_same _ _ _ _ (by decide)⟩

private theorem equal_run {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (here : s.pc = base + 52) :
    ∃ t, FramedReplay base s (equalTrace base) t ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.readReg64 (.gpr 0) = 0 := by
  refine return_run (first := 13) (last := 14) image live here rfl ?_ ?_
  · change execInstWithSvc noSyscalls (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = _
    change writeAt s 0 0 (s.pc + 4#64) = writeAt s 0 0 (base + 56)
    rw [here, BitVec.add_assoc]
    rfl
  · change (s.pc, none) = _
    rw [here]
    rfl

private theorem unequal_run {base : Address} {s : State} {x y : BitVec 64}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (here : s.pc = base + 60) (compare : s.pstate = compareFlags x y) :
    ∃ t, FramedReplay base s (unequalTrace base) t ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.readReg64 (.gpr 0) = (if x.ult y then 1 else 0) := by
  refine return_run (first := 15) (last := 16) image live here rfl ?_ ?_
  · change execInstWithSvc noSyscalls (.condSelect .W64 .CSINC (.gpr 0) .xzr .xzr .CS) s = _
    have carry : s.pstate.c = decide (y.toNat ≤ x.toNat) := by rw [compare, compare_carry]
    by_cases order : x.toNat < y.toNat
    · have notGe : ¬ y.toNat ≤ x.toNat := by omega
      simp [execInstWithSvc, ConditionHolds, carry, notGe, BitVec.ult, order,
        State.readReg, State.readReg64, State.writeReg, State.writeReg64,
        State.advancePC, State.setPC, writeAt, here, sitePC, BitVec.add_assoc] <;> rfl
    · have ge : y.toNat ≤ x.toNat := by omega
      simp [execInstWithSvc, ConditionHolds, carry, ge, BitVec.ult, order,
        State.readReg, State.readReg64, State.writeReg, State.writeReg64,
        State.advancePC, State.setPC, writeAt, here, sitePC, BitVec.add_assoc] <;> rfl
  · change (s.pc, none) = _
    rw [here]
    rfl

theorem Preserves.link {a b : State} (frame : Preserves a b) :
    b.readReg64 (.gpr 30) = a.readReg64 (.gpr 30) :=
  frame.registers _ (by simp [clobbered])

private theorem loop_run {base a b target : Address} {s : State} (i count : Nat)
    (remaining : i + count = 4)
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (here : s.pc = if count = 0 then base + 52 else base + 4)
    (lhs : s.readReg64 (.gpr 0) = a) (rhs : s.readReg64 (.gpr 1) = b)
    (key : s.readReg64 (.gpr 2) = target) (index : s.readReg64 (.gpr 3) = offset i)
    (leaseA : readable s a) (leaseB : readable s b) (leaseTarget : readable s target) :
    ∃ t, FramedReplay base s (loopTrace base a b target (word s.mem a) (word s.mem b) i count) t ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.readReg64 (.gpr 0) =
        Reference.Closer.scan (word s.mem a) (word s.mem b) (word s.mem target) i count := by
  induction count generalizing s i with
  | zero => exact equal_run image live (by simpa using here)
  | succ n ih =>
    have within : i < 4 := by omega
    have head : s.pc = base + 4 := by simpa using here
    obtain ⟨compared, scan, state⟩ := scan_run image live head lhs rhs key index
      (leaseA i within) (leaseB i within) (leaseTarget i within)
    have comparedFrame := scan.kept
    by_cases equal : word s.mem a i = word s.mem b i
    · obtain ⟨next, advance, newIndex, preservedA, newPC⟩ :=
        advance_run (comparedFrame.memory.symm ▸ image) (comparedFrame.live.trans live)
          (by simpa [equal] using state.pc) state.counter within
      have frame := comparedFrame.trans advance.kept
      have nextPC : next.pc = if n = 0 then base + 52 else base + 4 := by
        rw [newPC]
        by_cases last : n = 0
        · have outside : ¬ i + 1 < 4 := by omega
          simp [last, outside]
        · have inside : i + 1 < 4 := by omega
          simp [last, inside]
      have leftNext := preservedA.trans state.readA
      have rightNext : next.readReg64 (.gpr 1) = b :=
        (advance.kept.registers _ (by simp [clobbered])).trans state.readB
      have targetNext : next.readReg64 (.gpr 2) = target :=
        (advance.kept.registers _ (by simp [clobbered])).trans state.readTarget
      obtain ⟨final, tail, returned, value⟩ :=
        ih (i + 1) (by omega) (frame.memory.symm ▸ image) (frame.live.trans live) nextPC
          leftNext rightNext targetNext newIndex
          (by simpa only [readable, frame.memory] using leaseA)
          (by simpa only [readable, frame.memory] using leaseB)
          (by simpa only [readable, frame.memory] using leaseTarget)
      refine ⟨final, ?_, returned.trans frame.link, ?_⟩
      · rw [frame.memory] at tail
        simpa [loopTrace, equal] using scan.trans (advance.trans tail)
      · simpa [Reference.Closer.scan, equal, frame.memory] using value
    · obtain ⟨final, ending, returned, value⟩ :=
        unequal_run (comparedFrame.memory.symm ▸ image) (comparedFrame.live.trans live)
          (by simpa [equal] using state.pc) state.flags
      exact ⟨final, by simpa [loopTrace, equal] using scan.trans ending,
        returned.trans comparedFrame.link, by simpa [Reference.Closer.scan, equal] using value⟩

theorem replay (s : State) (loaded : ImageLoaded s.pc s.mem) (live : s.status = .Running)
    (leaseA : readable s (s.readReg64 (.gpr 0))) (leaseB : readable s (s.readReg64 (.gpr 1)))
    (leaseTarget : readable s (s.readReg64 (.gpr 2))) :
    ∃ final, FramedReplay s.pc s
      (callTrace s.pc (s.readReg64 (.gpr 0)) (s.readReg64 (.gpr 1)) (s.readReg64 (.gpr 2)) s.mem) final ∧
      final.pc = s.readReg64 (.gpr 30) ∧ final.readReg64 (.gpr 0) =
        Reference.Closer.compare (Reference.Closer.pack (word s.mem (s.readReg64 (.gpr 0))) 0 4)
          (Reference.Closer.pack (word s.mem (s.readReg64 (.gpr 1))) 0 4)
          (Reference.Closer.pack (word s.mem (s.readReg64 (.gpr 2))) 0 4) := by
  let start := writeAt s 3 0 (s.pc + 4)
  have setup : FramedReplay s.pc s [(s.pc, none)] start := setup_run loaded live rfl
  have frame := setup.kept
  obtain ⟨final, tail, returned, result⟩ :=
    loop_run (s := start) 0 4 (by decide) (frame.memory.symm ▸ loaded) (frame.live.trans live)
      rfl (write_other _ _ _ _ _ (by decide)) (write_other _ _ _ _ _ (by decide))
      (write_other _ _ _ _ _ (by decide)) (write_same _ _ _ _ (by decide))
      (by simpa only [readable, frame.memory] using leaseA)
      (by simpa only [readable, frame.memory] using leaseB)
      (by simpa only [readable, frame.memory] using leaseTarget)
  rw [frame.memory] at tail result
  exact ⟨final, setup.trans tail, returned.trans frame.link,
    result.trans (Reference.Closer.compare_words _ _ _).symm⟩

private theorem loop_trace_bound (base a b target : Address) (l r : Nat → BitVec 64) (i n : Nat) :
    (loopTrace base a b target l r i n).length ≤ 12 * n + 2 := by
  induction n generalizing i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    by_cases equal : l i = r i
    · simp only [loopTrace, equal, if_true, List.length_append]
      have tail := ih (i + 1)
      change 9 + (3 + (loopTrace base a b target l r (i + 1) n).length) ≤ 12 * (n + 1) + 2
      omega
    · simp only [loopTrace, equal, if_false, List.length_append]
      change 9 + 2 ≤ 12 * (n + 1) + 2
      omega

theorem callTrace_bound (base a b target : Address) (memory : Memory) :
    (callTrace base a b target memory).length ≤ 51 := by
  have bound := loop_trace_bound base a b target (word memory a) (word memory b) 0 4
  change (loopTrace base a b target (word memory a) (word memory b) 0 4).length + 1 ≤ 51
  omega

private theorem loop_reads (base a b target : Address) (l r : Nat → BitVec 64) (i n : Nat)
    (span : i + n ≤ 4) (read : Address × Nat)
    (found : read ∈ (loopTrace base a b target l r i n).filterMap Prod.snd) :
    ∃ j < 4, read = (a + offset j, 8) ∨ read = (b + offset j, 8) ∨ read = (target + offset j, 8) := by
  induction n generalizing i with
  | zero => simp [loopTrace, equalTrace] at found
  | succ n ih =>
    have bound : i < 4 := by omega
    by_cases equal : l i = r i
    · simp only [loopTrace, equal, if_true, List.filterMap_append] at found
      rcases List.mem_append.mp found with head | tail
      · exact ⟨i, bound, by simpa [scanTrace] using head⟩
      · have saved : read ∈ (loopTrace base a b target l r (i + 1) n).filterMap Prod.snd := by
          simpa [advanceTrace] using tail
        exact ih (i + 1) (by omega) saved
    · simp only [loopTrace, equal, if_false, List.filterMap_append] at found
      have head : read ∈ (scanTrace base a b target i).filterMap Prod.snd := by
        simpa [unequalTrace] using found
      exact ⟨i, bound, by simpa [scanTrace] using head⟩

theorem callTrace_reads (base a b target : Address) (memory : Memory) (read : Address × Nat)
    (found : read ∈ (callTrace base a b target memory).filterMap Prod.snd) :
    ∃ i < 4, read = (a + offset i, 8) ∨ read = (b + offset i, 8) ∨ read = (target + offset i, 8) :=
  loop_reads base a b target (word memory a) (word memory b) 0 4 (by decide) read found

theorem loopTrace_congr (base a b target : Address) (l r l' r' : Nat → BitVec 64) (i n : Nat)
    (words : ∀ j, i ≤ j → j < i + n → l j = l' j ∧ r j = r' j) :
    loopTrace base a b target l r i n = loopTrace base a b target l' r' i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨left, right⟩ := words i (by omega) (by omega)
    simp only [loopTrace, left, right, ih (i + 1) (fun j lo hi => words j (by omega) (by omega))]

end Discv5.Model.Closer.ARM64
