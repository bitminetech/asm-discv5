import Proofs.Discv5NodeCountARM64

namespace Discv5.Model.NodeCount.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry add_exact)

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

theorem FramedReplay.raw {base : Address} {s t : State} {trace : List Observation}
    (run : FramedReplay base s trace t) : Replay base s trace t := by
  induction run with
  | done => exact .done _
  | next step _ _ ih => exact step.trans ih

theorem FramedReplay.kept {base : Address} {s t : State} {trace : List Observation}
    (run : FramedReplay base s trace t) : Preserves s t := by
  induction run with
  | done => exact .refl _
  | next _ frame _ ih => exact frame.trans ih

structure Cursor (base : Address) (site : Fin 29) (s : State) : Prop where
  loaded : ImageLoaded base s.mem
  here : s.pc = sitePC base site
  live : s.status = .Running

theorem Cursor.step {base : Address} {s t : State} {site : Fin 29} {event : Observation}
    (start : Cursor base site s)
    (effect : (program base).evalInst instructions[site.val]! s = t)
    (obs : observe instructions[site.val]! s = event) (frame : Preserves s t) :
    FramedReplay base s [event] t := by
  have step := replay_at site start.loaded start.live start.here effect
  rw [obs] at step
  exact .next step frame (.done _)

theorem Cursor.next {base : Address} {s t : State} {a b : Fin 29}
    (start : Cursor base a s) (frame : Preserves s t) (here : t.pc = sitePC base b) :
    Cursor base b t :=
  ⟨frame.memory.symm ▸ start.loaded, here, frame.live.trans start.live⟩

theorem write_same (s : State) (reg : BitVec 5) (value pc : Address)
    (stored : reg ≠ 31#5) :
    (writeAt s reg value pc).readReg64 (.gpr reg) = value := by
  simp [writeAt, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, stored]

theorem write_other (s : State) (reg other : BitVec 5) (value pc : Address)
    (distinct : other ≠ reg) :
    (writeAt s reg value pc).readReg64 (.gpr other) = s.readReg64 (.gpr other) := by
  by_cases stored : reg = 31#5 <;>
    simp [writeAt, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      distinct, stored]

theorem eval_constant (s : State) (dst : BitVec 5) (value : BitVec 16) (dstOK : dst ≠ 31#5) :
    execInstWithSvc noSyscalls (constant dst value) s =
      writeAt s dst (value.zeroExtend 64) (s.pc + 4#64) := by
  simp [constant, execInstWithSvc, execMoveWide, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, writeAt, dstOK]

theorem eval_move (s : State) (dst src : BitVec 5) (dstOK : dst ≠ 31#5) :
    execInstWithSvc noSyscalls (move dst src) s =
      writeAt s dst (s.readReg64 (.gpr src)) (s.pc + 4#64) := by
  simp [move, execInstWithSvc, evalLogical, shiftVal, shift64, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, State.setPC, writeAt, dstOK]

theorem eval_add (s : State) (dst src : BitVec 5) (value : BitVec 12) (dstOK : dst ≠ 31#5) :
    execInstWithSvc noSyscalls (add dst src value) s =
      writeAt s dst (s.readReg64 (.gpr src) + value.zeroExtend 64) (s.pc + 4#64) := by
  have sum := add_exact (s.readReg64 (.gpr src)) (value.zeroExtend 64)
  change (s.writeReg64 (.gpr dst)
      (evalAddSub .W64 .ADD (s.readReg64 (.gpr src)) (value.zeroExtend 64) none).1).advancePC = _
  rw [sum]
  simp [State.writeReg64, State.advancePC, State.setPC, writeAt, dstOK]

theorem eval_compare (s : State) (left right : BitVec 5) :
    execInstWithSvc noSyscalls (compare left right) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr left)) (s.readReg64 (.gpr right)))).advancePC := by
  simp [compare, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg, State.writeReg,
    State.setPState, State.writeReg64, compareFlags]

theorem eval_load8 (s : State) (dst src : BitVec 5) (off : Address)
    (dstOK : dst ≠ 31#5) (readable : s.mem.canRead (s.readReg64 (.gpr src) + off) 1 = true) :
    execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off)) s =
      writeAt s dst ((s.mem.read8 (s.readReg64 (.gpr src) + off)).zeroExtend 64) (s.pc + 4#64) := by
  simp [execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    MemWidth.bytes, Memory.readSized, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, writeAt, readable, dstOK]

theorem eval_load64 (s : State) (dst src : BitVec 5) (off : Address)
    (dstOK : dst ≠ 31#5) (readable : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true) :
    execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s =
      writeAt s dst (s.mem.read64 (s.readReg64 (.gpr src) + off)) (s.pc + 4#64) := by
  simp [execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    MemWidth.bytes, Memory.readSized, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, writeAt, readable, dstOK]

theorem site_add (base : Address) (a b : Fin 29) (offset : Address)
    (distance : BitVec.ofNat 64 (4 * a.val) + offset = BitVec.ofNat 64 (4 * b.val)) :
    sitePC base a + offset = sitePC base b := by
  simpa only [sitePC, BitVec.add_assoc] using congrArg (base + ·) distance

theorem Cursor.write {base : Address} {s : State} {a b : Fin 29}
    (start : Cursor base a s) (dst : BitVec 5) (value : Address) (read : Option (Address × Nat))
    (allowed : clobbered dst)
    (effect : (program base).evalInst instructions[a.val]! s =
      writeAt s dst value (sitePC base b))
    (event : observe instructions[a.val]! s = (sitePC base a, read)) :
    let t := writeAt s dst value (sitePC base b)
    FramedReplay base s [(sitePC base a, read)] t ∧ Cursor base b t :=
  ⟨start.step effect event (preserves_write s dst value _ allowed),
    start.next (preserves_write s dst value _ allowed) rfl⟩

theorem Cursor.branch {base : Address} {s : State} {a b : Fin 29}
    (start : Cursor base a s)
    (effect : (program base).evalInst instructions[a.val]! s = s.setPC (sitePC base b))
    (event : observe instructions[a.val]! s = (sitePC base a, none)) :
    let t := s.setPC (sitePC base b)
    FramedReplay base s [(sitePC base a, none)] t ∧ Cursor base b t :=
  ⟨start.step effect event (preserves_pc s _), start.next (preserves_pc s _) rfl⟩

theorem Cursor.flags {base : Address} {s : State} {a b : Fin 29}
    (start : Cursor base a s) (flags : PState)
    (effect : (program base).evalInst instructions[a.val]! s =
      (s.setPState flags).setPC (sitePC base b))
    (event : observe instructions[a.val]! s = (sitePC base a, none)) :
    let t := (s.setPState flags).setPC (sitePC base b)
    FramedReplay base s [(sitePC base a, none)] t ∧ Cursor base b t :=
  ⟨start.step effect event (preserves_flags s flags _), start.next (preserves_flags s flags _) rfl⟩

theorem site0 {base : Address} {s : State} (start : Cursor base 0 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 0) + 8#64) 8 = true) :
    let t := writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 0) + 8#64)) (sitePC base 1)
    FramedReplay base s [(sitePC base 0, some ((s.readReg64 (.gpr 0) + 8#64), 8))] t ∧ Cursor base 1 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 8)) s = _
    rw [eval_load64 s 9 0 8 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 0 1 4 (by decide))
  · change (s.pc, some ((s.readReg64 (.gpr 0) + 8#64), 8)) = _; rw [start.here]

theorem site1 {base : Address} {s : State} (start : Cursor base 1 s) :
    let t := writeAt s 10 (s.readReg64 (.gpr 9) + 2096#64) (sitePC base 2)
    FramedReplay base s [(sitePC base 1, none)] t ∧ Cursor base 2 t := by
  apply start.write 10 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (add 10 9 2096) s = _
    rw [eval_add s 10 9 2096 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 1 2 4 (by decide))
  · change (s.pc, none) = _; rw [start.here]

theorem site2 {base : Address} {s : State} (start : Cursor base 2 s) :
    let t := writeAt s 11 442#64 (sitePC base 3)
    FramedReplay base s [(sitePC base 2, none)] t ∧ Cursor base 3 t := by
  apply start.write 11 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (constant 11 442) s = _
    rw [eval_constant s 11 442 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 2 3 4 (by decide))
  · change (s.pc, none) = _; rw [start.here]

theorem site3 {base : Address} {s : State} (start : Cursor base 3 s) :
    let t := writeAt s 0 0#64 (sitePC base 4)
    FramedReplay base s [(sitePC base 3, none)] t ∧ Cursor base 4 t := by
  apply start.write 0 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (constant 0 0) s = _
    rw [eval_constant s 0 0 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 3 4 4 (by decide))
  · change (s.pc, none) = _; rw [start.here]

theorem site4 {base : Address} {s : State} (start : Cursor base 4 s) :
    let t := writeAt s 12 0#64 (sitePC base 5)
    FramedReplay base s [(sitePC base 4, none)] t ∧ Cursor base 5 t := by
  apply start.write 12 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (constant 12 0) s = _
    rw [eval_constant s 12 0 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 4 5 4 (by decide))
  · change (s.pc, none) = _; rw [start.here]

theorem site5 {base : Address} {s : State} (start : Cursor base 5 s) :
    let t := writeAt s 13 0#64 (sitePC base 6)
    FramedReplay base s [(sitePC base 5, none)] t ∧ Cursor base 6 t := by
  apply start.write 13 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (constant 13 0) s = _
    rw [eval_constant s 13 0 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 5 6 4 (by decide))
  · change (s.pc, none) = _; rw [start.here]

theorem site6 {base : Address} {s : State} (start : Cursor base 6 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 10) + 104#64) 1 = true) :
    let t := writeAt s 9 ((s.mem.read8 (s.readReg64 (.gpr 10) + 104#64)).zeroExtend 64) (sitePC base 7)
    FramedReplay base s [(sitePC base 6, some ((s.readReg64 (.gpr 10) + 104#64), 1))] t ∧ Cursor base 7 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 104)) s = _
    rw [eval_load8 s 9 10 104 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 6 7 4 (by decide))
  · change (s.pc, some ((s.readReg64 (.gpr 10) + 104#64), 1)) = _; rw [start.here]

theorem site9 {base : Address} {s : State} (start : Cursor base 9 s) :
    let t := writeAt s 12 (s.readReg64 (.gpr 10)) (sitePC base 10)
    FramedReplay base s [(sitePC base 9, none)] t ∧ Cursor base 10 t := by
  apply start.write 12 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (move 12 10) s = _
    rw [eval_move s 12 10 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 9 10 4 (by decide))
  · change (s.pc, none) = _; rw [start.here]

theorem site13 {base : Address} {s : State} (start : Cursor base 13 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 10) + 105#64) 1 = true) :
    let t := writeAt s 9 ((s.mem.read8 (s.readReg64 (.gpr 10) + 105#64)).zeroExtend 64) (sitePC base 14)
    FramedReplay base s [(sitePC base 13, some ((s.readReg64 (.gpr 10) + 105#64), 1))] t ∧ Cursor base 14 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 105)) s = _
    rw [eval_load8 s 9 10 105 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 13 14 4 (by decide))
  · change (s.pc, some ((s.readReg64 (.gpr 10) + 105#64), 1)) = _; rw [start.here]

theorem site16 {base : Address} {s : State} (start : Cursor base 16 s) :
    let t := writeAt s 0 (s.readReg64 (.gpr 0) + 1#64) (sitePC base 17)
    FramedReplay base s [(sitePC base 16, none)] t ∧ Cursor base 17 t := by
  apply start.write 0 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (add 0 0 1) s = _
    rw [eval_add s 0 0 1 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 16 17 4 (by decide))
  · change (s.pc, none) = _; rw [start.here]

theorem site18 {base : Address} {s : State} (start : Cursor base 18 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 10) + 120#64) 8 = true) :
    let t := writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 10) + 120#64)) (sitePC base 19)
    FramedReplay base s [(sitePC base 18, some ((s.readReg64 (.gpr 10) + 120#64), 8))] t ∧ Cursor base 19 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 120)) s = _
    rw [eval_load64 s 9 10 120 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 18 19 4 (by decide))
  · change (s.pc, some ((s.readReg64 (.gpr 10) + 120#64), 8)) = _; rw [start.here]

theorem site19 {base : Address} {s : State} (start : Cursor base 19 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 13) + 120#64) 8 = true) :
    let t := writeAt s 14 (s.mem.read64 (s.readReg64 (.gpr 13) + 120#64)) (sitePC base 20)
    FramedReplay base s [(sitePC base 19, some ((s.readReg64 (.gpr 13) + 120#64), 8))] t ∧ Cursor base 20 t := by
  apply start.write 14 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 14) (.Offset (.gpr 13) 120)) s = _
    rw [eval_load64 s 14 13 120 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 19 20 4 (by decide))
  · change (s.pc, some ((s.readReg64 (.gpr 13) + 120#64), 8)) = _; rw [start.here]

theorem site22 {base : Address} {s : State} (start : Cursor base 22 s) :
    let t := writeAt s 13 (s.readReg64 (.gpr 10)) (sitePC base 23)
    FramedReplay base s [(sitePC base 22, none)] t ∧ Cursor base 23 t := by
  apply start.write 13 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (move 13 10) s = _
    rw [eval_move s 13 10 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 22 23 4 (by decide))
  · change (s.pc, none) = _; rw [start.here]

theorem site23 {base : Address} {s : State} (start : Cursor base 23 s) :
    let t := writeAt s 10 (s.readReg64 (.gpr 10) + 448#64) (sitePC base 24)
    FramedReplay base s [(sitePC base 23, none)] t ∧ Cursor base 24 t := by
  apply start.write 10 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (add 10 10 448) s = _
    rw [eval_add s 10 10 448 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 23 24 4 (by decide))
  · change (s.pc, none) = _; rw [start.here]

theorem site26 {base : Address} {s : State} (start : Cursor base 26 s) :
    let t := writeAt s 1 (s.readReg64 (.gpr 12)) (sitePC base 27)
    FramedReplay base s [(sitePC base 26, none)] t ∧ Cursor base 27 t := by
  apply start.write 1 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (move 1 12) s = _
    rw [eval_move s 1 12 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 26 27 4 (by decide))
  · change (s.pc, none) = _; rw [start.here]

theorem site27 {base : Address} {s : State} (start : Cursor base 27 s) :
    let t := writeAt s 2 (s.readReg64 (.gpr 13)) (sitePC base 28)
    FramedReplay base s [(sitePC base 27, none)] t ∧ Cursor base 28 t := by
  apply start.write 2 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (move 2 13) s = _
    rw [eval_move s 2 13 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 27 28 4 (by decide))
  · change (s.pc, none) = _; rw [start.here]

theorem site11 {base : Address} {s : State} (start : Cursor base 11 s) :
    let flags := compareFlags (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 2))
    let t := (s.setPState flags).setPC (sitePC base 12)
    FramedReplay base s [(sitePC base 11, none)] t ∧ Cursor base 12 t := by
  apply start.flags
  · change execInstWithSvc noSyscalls (compare 9 2) s = _
    rw [eval_compare]
    change (s.setPState _).setPC (s.pc + 4) = _
    rw [start.here, site_add base 11 12 4 (by decide)]
  · change (s.pc, none) = _
    rw [start.here]

theorem site14 {base : Address} {s : State} (start : Cursor base 14 s) :
    let flags := compareFlags (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 1))
    let t := (s.setPState flags).setPC (sitePC base 15)
    FramedReplay base s [(sitePC base 14, none)] t ∧ Cursor base 15 t := by
  apply start.flags
  · change execInstWithSvc noSyscalls (compare 9 1) s = _
    rw [eval_compare]
    change (s.setPState _).setPC (s.pc + 4) = _
    rw [start.here, site_add base 14 15 4 (by decide)]
  · change (s.pc, none) = _
    rw [start.here]

theorem site20 {base : Address} {s : State} (start : Cursor base 20 s) :
    let flags := compareFlags (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 14))
    let t := (s.setPState flags).setPC (sitePC base 21)
    FramedReplay base s [(sitePC base 20, none)] t ∧ Cursor base 21 t := by
  apply start.flags
  · change execInstWithSvc noSyscalls (compare 9 14) s = _
    rw [eval_compare]
    change (s.setPState _).setPC (s.pc + 4) = _
    rw [start.here, site_add base 20 21 4 (by decide)]
  · change (s.pc, none) = _
    rw [start.here]

theorem site7 {base : Address} {s : State} (start : Cursor base 7 s) :
    let target : Fin 29 := if s.readReg .W32 (.gpr 9) = 0#64 then 8 else 11
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 7, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if ((s.readReg .W32 (.gpr 9) == 0) != true) then s.setPC (s.pc + 16#64)
      else s.setPC (s.pc + 4#64)) = _
    have taken := site_add base 7 11 16#64 (by decide)
    have fall := site_add base 7 8 (4#64) (by decide)
    rw [start.here, taken, fall]
    simp
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site8 {base : Address} {s : State} (start : Cursor base 8 s) :
    let target : Fin 29 := if s.readReg .W64 (.gpr 12) = 0#64 then 9 else 23
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 8, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if ((s.readReg .W64 (.gpr 12) == 0) != true) then s.setPC (s.pc + 60#64)
      else s.setPC (s.pc + 4#64)) = _
    have taken := site_add base 8 23 60#64 (by decide)
    have fall := site_add base 8 9 (4#64) (by decide)
    rw [start.here, taken, fall]
    simp
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site12 {base : Address} {s : State} (start : Cursor base 12 s) :
    let target : Fin 29 := if ! s.pstate.z then 23 else 13
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 12, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if ! s.pstate.z then s.setPC (s.pc + 44#64)
      else s.setPC (s.pc + 4#64)) = _
    have taken := site_add base 12 23 44#64 (by decide)
    have fall := site_add base 12 13 (4#64) (by decide)
    rw [start.here, taken, fall]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site15 {base : Address} {s : State} (start : Cursor base 15 s) :
    let target : Fin 29 := if ! s.pstate.z then 23 else 16
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 15, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if ! s.pstate.z then s.setPC (s.pc + 32#64)
      else s.setPC (s.pc + 4#64)) = _
    have taken := site_add base 15 23 32#64 (by decide)
    have fall := site_add base 15 16 (4#64) (by decide)
    rw [start.here, taken, fall]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site17 {base : Address} {s : State} (start : Cursor base 17 s) :
    let target : Fin 29 := if s.readReg .W64 (.gpr 13) == 0 then 22 else 18
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 17, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if s.readReg .W64 (.gpr 13) == 0 then s.setPC (s.pc + 20#64)
      else s.setPC (s.pc + 4#64)) = _
    have taken := site_add base 17 22 20#64 (by decide)
    have fall := site_add base 17 18 (4#64) (by decide)
    rw [start.here, taken, fall]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site21 {base : Address} {s : State} (start : Cursor base 21 s) :
    let target : Fin 29 := if s.pstate.c then 23 else 22
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 21, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if s.pstate.c then s.setPC (s.pc + 8#64)
      else s.setPC (s.pc + 4#64)) = _
    have taken := site_add base 21 23 8#64 (by decide)
    have fall := site_add base 21 22 (4#64) (by decide)
    rw [start.here, taken, fall]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site25 {base : Address} {s : State} (start : Cursor base 25 s) :
    let target : Fin 29 := if ! s.pstate.z then 6 else 26
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 25, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if ! s.pstate.z then s.setPC (s.pc + (-76#64))
      else s.setPC (s.pc + 4#64)) = _
    have taken := site_add base 25 6 (-76#64) (by decide)
    have fall := site_add base 25 26 (4#64) (by decide)
    rw [start.here, taken, fall]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site10 {base : Address} {s : State} (start : Cursor base 10 s) :
    let t := s.setPC (sitePC base 23)
    FramedReplay base s [(sitePC base 10, none)] t ∧ Cursor base 23 t := by
  apply start.branch
  · change s.setPC (s.pc + 52#64) = _
    rw [start.here, site_add base 10 23 52#64 (by decide)]
  · change (s.pc, none) = _
    rw [start.here]

theorem site28 {base : Address} {s : State} (start : Cursor base 28 s) :
    FramedReplay base s [(sitePC base 28, none)] (s.setPC (s.readReg64 (.gpr 30))) := by
  refine start.step rfl ?_ (preserves_pc s _)
  change (s.pc, none) = _
  rw [start.here]

private theorem subtract (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem site24 {base : Address} {s : State} (start : Cursor base 24 s) :
    let counter := s.readReg64 (.gpr 11)
    let flags := compareFlags counter (1#64)
    let t := (writeAt s 11 (counter - 1) (sitePC base 25)).setPState flags
    FramedReplay base s [(sitePC base 24, none)] t ∧ Cursor base 25 t := by
  dsimp only
  have frame : Preserves s ((writeAt s 11 (s.readReg64 (.gpr 11) - 1)
      (sitePC base 25)).setPState (compareFlags (s.readReg64 (.gpr 11)) 1)) :=
    (preserves_write s 11 _ _ (by unfold clobbered; decide)).trans
      (preserves_flags _ _ _)
  refine ⟨start.step ?_ ?_ frame, start.next frame rfl⟩
  · change ((s.writeReg64 (.gpr 11)
        (AddWithCarry64 (s.readReg64 (.gpr 11)) (~~~1#64) true).1).setPState
          (compareFlags (s.readReg64 (.gpr 11)) 1)).setPC (s.pc + 4#64) = _
    rw [subtract, start.here, site_add base 24 25 4#64 (by decide)]
    rfl
  · change (s.pc, none) = _
    rw [start.here]

end Discv5.Model.NodeCount.ARM64
