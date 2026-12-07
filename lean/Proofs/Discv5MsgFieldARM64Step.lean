import Proofs.Discv5MsgFieldARM64

namespace Discv5.Model.MsgField.ARM64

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

structure Cursor (base : Address) (site : Fin 18) (s : State) : Prop where
  loaded : ImageLoaded base s.mem
  here : s.pc = sitePC base site
  live : s.status = .Running

theorem Cursor.step {base : Address} {s t : State} {site : Fin 18} {event : Observation}
    (start : Cursor base site s)
    (effect : (program base).evalInst instructions[site.val]! s = t)
    (obs : observe instructions[site.val]! s = event) (frame : Preserves s t) :
    FramedReplay base s [event] t := by
  have step := replay_at site start.loaded start.live start.here effect
  rw [obs] at step
  exact .next step frame (.done _)

theorem Cursor.next {base : Address} {s t : State} {a b : Fin 18}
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

theorem eval_compare (s : State) (left right : BitVec 5) :
    execInstWithSvc noSyscalls (compare left right) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr left)) (s.readReg64 (.gpr right)))).advancePC := by
  simp [compare, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg, State.writeReg,
    State.setPState, State.writeReg64, compareFlags]

theorem eval_load64 (s : State) (dst src : BitVec 5) (off : Address)
    (dstOK : dst ≠ 31#5) (readable : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true) :
    execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s =
      writeAt s dst (s.mem.read64 (s.readReg64 (.gpr src) + off)) (s.pc + 4#64) := by
  simp [execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    MemWidth.bytes, Memory.readSized, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, writeAt, readable, dstOK]

theorem site_add (base : Address) (a b : Fin 18) (offset : Address)
    (distance : BitVec.ofNat 64 (4 * a.val) + offset = BitVec.ofNat 64 (4 * b.val)) :
    sitePC base a + offset = sitePC base b := by
  simpa only [sitePC, BitVec.add_assoc] using congrArg (base + ·) distance

theorem Cursor.write {base : Address} {s : State} {a b : Fin 18}
    (start : Cursor base a s) (dst : BitVec 5) (value : Address) (read : Option (Address × Nat))
    (allowed : clobbered dst)
    (effect : (program base).evalInst instructions[a.val]! s =
      writeAt s dst value (sitePC base b))
    (event : observe instructions[a.val]! s = (sitePC base a, read)) :
    let t := writeAt s dst value (sitePC base b)
    FramedReplay base s [(sitePC base a, read)] t ∧ Cursor base b t :=
  ⟨start.step effect event (preserves_write s dst value _ allowed),
    start.next (preserves_write s dst value _ allowed) rfl⟩

theorem Cursor.branch {base : Address} {s : State} {a b : Fin 18}
    (start : Cursor base a s)
    (effect : (program base).evalInst instructions[a.val]! s = s.setPC (sitePC base b))
    (event : observe instructions[a.val]! s = (sitePC base a, none)) :
    let t := s.setPC (sitePC base b)
    FramedReplay base s [(sitePC base a, none)] t ∧ Cursor base b t :=
  ⟨start.step effect event (preserves_pc s _), start.next (preserves_pc s _) rfl⟩

theorem Cursor.flags {base : Address} {s : State} {a b : Fin 18}
    (start : Cursor base a s) (flags : PState)
    (effect : (program base).evalInst instructions[a.val]! s =
      (s.setPState flags).setPC (sitePC base b))
    (event : observe instructions[a.val]! s = (sitePC base a, none)) :
    let t := (s.setPState flags).setPC (sitePC base b)
    FramedReplay base s [(sitePC base a, none)] t ∧ Cursor base b t :=
  ⟨start.step effect event (preserves_flags s flags _), start.next (preserves_flags s flags _) rfl⟩

private theorem subtract (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem eval_addShift (s : State) (dst left right : BitVec 5) (amount : Nat) (inside : amount < 64)
    (allowed : dst ≠ 31#5) :
    execInstWithSvc noSyscalls (addShift dst left right amount) s =
      writeAt s dst (s.readReg64 (.gpr left) + (s.readReg64 (.gpr right) <<< amount))
        (s.pc + 4#64) := by
  change (s.writeReg64 (.gpr dst)
    (evalAddSub .W64 .ADD (s.readReg64 (.gpr left)) (s.readReg64 (.gpr right) <<< (amount % 64)) none).1).advancePC = _
  rw [add_exact, Nat.mod_eq_of_lt inside]
  simp [State.writeReg64, State.advancePC, State.setPC, writeAt, allowed]

theorem eval_sub (s : State) :
    execInstWithSvc noSyscalls (.addSubImm .W64 .SUB (.gpr 1) (.gpr 1) 1 false) s =
      writeAt s 1 (s.readReg64 (.gpr 1) - 1#64) (s.pc + 4#64) := by
  change (s.writeReg64 (.gpr 1)
    (AddWithCarry64 (s.readReg64 (.gpr 1)) (~~~1#64) true).1).advancePC = _
  rw [subtract]
  rfl

theorem site0 {base : Address} {s : State} (start : Cursor base 0 s) :
    let t := writeAt s 9 (23776#64) (sitePC base 1)
    FramedReplay base s [(sitePC base 0, none)] t ∧ Cursor base 1 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (constant 9 23776) s = _
    rw [eval_constant s 9 23776 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 0 1 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site1 {base : Address} {s : State} (start : Cursor base 1 s) :
    let t := writeAt s 9 (s.readReg64 (.gpr 0) + (s.readReg64 (.gpr 9) <<< 0)) (sitePC base 2)
    FramedReplay base s [(sitePC base 1, none)] t ∧ Cursor base 2 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (addShift 9 0 9) s = _
    rw [eval_addShift s 9 0 9 0 (by decide) (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 1 2 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site2 {base : Address} {s : State} (start : Cursor base 2 s)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 9) + 8#64) 8 = true) :
    let t := writeAt s 10 (s.mem.read64 (s.readReg64 (.gpr 9) + 8#64)) (sitePC base 3)
    FramedReplay base s [(sitePC base 2, some (s.readReg64 (.gpr 9) + 8#64, 8))] t ∧ Cursor base 3 t := by
  apply start.write 10 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 9) 8)) s = _
    rw [eval_load64 s 10 9 8 (by decide) allowed, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 2 3 4 (by decide))
  · change (s.pc, some (s.readReg64 (.gpr 9) + 8#64, 8)) = _
    rw [start.here]

theorem site3 {base : Address} {s : State} (start : Cursor base 3 s) :
    let t := writeAt s 9 (s.readReg64 (.gpr 9) + (s.readReg64 (.gpr 10) <<< 0)) (sitePC base 4)
    FramedReplay base s [(sitePC base 3, none)] t ∧ Cursor base 4 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (addShift 9 9 10) s = _
    rw [eval_addShift s 9 9 10 0 (by decide) (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 3 4 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site4 {base : Address} {s : State} (start : Cursor base 4 s)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 9) + 24#64) 8 = true) :
    let t := writeAt s 11 (s.mem.read64 (s.readReg64 (.gpr 9) + 24#64)) (sitePC base 5)
    FramedReplay base s [(sitePC base 4, some (s.readReg64 (.gpr 9) + 24#64, 8))] t ∧ Cursor base 5 t := by
  apply start.write 11 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 9) 24)) s = _
    rw [eval_load64 s 11 9 24 (by decide) allowed, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 4 5 4 (by decide))
  · change (s.pc, some (s.readReg64 (.gpr 9) + 24#64, 8)) = _
    rw [start.here]

theorem site5 {base : Address} {s : State} (start : Cursor base 5 s) :
    let t := writeAt s 10 (1#64) (sitePC base 6)
    FramedReplay base s [(sitePC base 5, none)] t ∧ Cursor base 6 t := by
  apply start.write 10 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (constant 10 1) s = _
    rw [eval_constant s 10 1 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 5 6 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site8 {base : Address} {s : State} (start : Cursor base 8 s) :
    let t := writeAt s 12 (s.readReg64 (.gpr 9) + (s.readReg64 (.gpr 10) <<< 5)) (sitePC base 9)
    FramedReplay base s [(sitePC base 8, none)] t ∧ Cursor base 9 t := by
  apply start.write 12 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (addShift 12 9 10 5) s = _
    rw [eval_addShift s 12 9 10 5 (by decide) (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 8 9 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site10 {base : Address} {s : State} (start : Cursor base 10 s) :
    let t := writeAt s 1 (s.readReg64 (.gpr 1) - 1#64) (sitePC base 11)
    FramedReplay base s [(sitePC base 10, none)] t ∧ Cursor base 11 t := by
  apply start.write 1 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.addSubImm .W64 .SUB (.gpr 1) (.gpr 1) 1 false) s = _
    rw [eval_sub s, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 10 11 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site11 {base : Address} {s : State} (start : Cursor base 11 s)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 12) + 24#64) 8 = true) :
    let t := writeAt s 13 (s.mem.read64 (s.readReg64 (.gpr 12) + 24#64)) (sitePC base 12)
    FramedReplay base s [(sitePC base 11, some (s.readReg64 (.gpr 12) + 24#64, 8))] t ∧ Cursor base 12 t := by
  apply start.write 13 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 12) 24)) s = _
    rw [eval_load64 s 13 12 24 (by decide) allowed, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 11 12 4 (by decide))
  · change (s.pc, some (s.readReg64 (.gpr 12) + 24#64, 8)) = _
    rw [start.here]

theorem site12 {base : Address} {s : State} (start : Cursor base 12 s) :
    let t := writeAt s 10 (s.readReg64 (.gpr 10) + (s.readReg64 (.gpr 13) <<< 0)) (sitePC base 13)
    FramedReplay base s [(sitePC base 12, none)] t ∧ Cursor base 13 t := by
  apply start.write 10 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (addShift 10 10 13) s = _
    rw [eval_addShift s 10 10 13 0 (by decide) (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 12 13 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site14 {base : Address} {s : State} (start : Cursor base 14 s) :
    let t := writeAt s 0 (0#64) (sitePC base 15)
    FramedReplay base s [(sitePC base 14, none)] t ∧ Cursor base 15 t := by
  apply start.write 0 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (constant 0 0) s = _
    rw [eval_constant s 0 0 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 14 15 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site16 {base : Address} {s : State} (start : Cursor base 16 s) :
    let t := writeAt s 0 (s.readReg64 (.gpr 12)) (sitePC base 17)
    FramedReplay base s [(sitePC base 16, none)] t ∧ Cursor base 17 t := by
  apply start.write 0 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (move 0 12) s = _
    rw [eval_move s 0 12 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 16 17 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site6 {base : Address} {s : State} (start : Cursor base 6 s) :
    let flags := compareFlags (s.readReg64 (.gpr 10)) (s.readReg64 (.gpr 11))
    let t := (s.setPState flags).setPC (sitePC base 7)
    FramedReplay base s [(sitePC base 6, none)] t ∧ Cursor base 7 t := by
  apply start.flags
  · change execInstWithSvc noSyscalls (compare 10 11) s = _
    rw [eval_compare]
    change (s.setPState _).setPC (s.pc + 4) = _
    rw [start.here, site_add base 6 7 4 (by decide)]
  · change (s.pc, none) = _
    rw [start.here]

theorem site7 {base : Address} {s : State} (start : Cursor base 7 s) :
    let target : Fin 18 := if s.pstate.c then 14 else 8
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 7, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if s.pstate.c then s.setPC (s.pc + 28#64)
      else s.setPC (s.pc + 4#64)) = _
    rw [start.here, site_add base 7 14 28#64 (by decide),
      site_add base 7 8 4#64 (by decide)]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site9 {base : Address} {s : State} (start : Cursor base 9 s) :
    let target : Fin 18 := if s.readReg .W64 (.gpr 1) == 0 then 16 else 10
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 9, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if s.readReg .W64 (.gpr 1) == 0 then s.setPC (s.pc + 28#64)
      else s.setPC (s.pc + 4#64)) = _
    rw [start.here, site_add base 9 16 28#64 (by decide),
      site_add base 9 10 4#64 (by decide)]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site13 {base : Address} {s : State} (start : Cursor base 13 s) :
    let t := s.setPC (sitePC base 6)
    FramedReplay base s [(sitePC base 13, none)] t ∧ Cursor base 6 t := by
  apply start.branch
  · change s.setPC (s.pc + (-28#64)) = _
    rw [start.here, site_add base 13 6 (-28#64) (by decide)]
  · change (s.pc, none) = _
    rw [start.here]

theorem site15 {base : Address} {s : State} (start : Cursor base 15 s) :
    FramedReplay base s [(sitePC base 15, none)] (s.setPC (s.readReg64 (.gpr 30))) := by
  refine start.step rfl ?_ (preserves_pc s _)
  change (s.pc, none) = _
  rw [start.here]

theorem site17 {base : Address} {s : State} (start : Cursor base 17 s) :
    FramedReplay base s [(sitePC base 17, none)] (s.setPC (s.readReg64 (.gpr 30))) := by
  refine start.step rfl ?_ (preserves_pc s _)
  change (s.pc, none) = _
  rw [start.here]

theorem pc_read (s : State) (pc : Address) (reg : BitVec 5) :
    (s.setPC pc).readReg64 (.gpr reg) = s.readReg64 (.gpr reg) := rfl

theorem flags_read (s : State) (flags : PState) (reg : BitVec 5) :
    (s.setPState flags).readReg64 (.gpr reg) = s.readReg64 (.gpr reg) := rfl

theorem write_read (s : State) (dst reg : BitVec 5) (value pc : Address)
    (stored : dst ≠ 31#5) :
    (writeAt s dst value pc).readReg64 (.gpr reg) =
      if reg = dst then value else s.readReg64 (.gpr reg) := by
  by_cases same : reg = dst
  · subst reg
    simpa using write_same s dst value pc stored
  · simpa only [if_neg same] using write_other s dst reg value pc same

theorem write_mem (s : State) (reg : BitVec 5) (value pc : Address) :
    (writeAt s reg value pc).mem = s.mem := by
  by_cases h : reg = 31#5 <;> simp [writeAt, State.writeReg64, State.setPC, h]

end Discv5.Model.MsgField.ARM64
