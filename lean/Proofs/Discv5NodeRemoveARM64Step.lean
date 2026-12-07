import Proofs.Discv5NodeRemoveARM64Cells

namespace Discv5.Model.NodeRemove.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry add_exact)

def OutsideEvent (event : Observation) (a : Address) : Prop :=
  match event.2 with
  | some (.write p width) => ∀ i < width, a ≠ p + BitVec.ofNat 64 i
  | _ => True

def CellFrame (s t : State) (event : Observation) : Prop :=
  ∀ a, OutsideEvent event a → t.mem.cells a = s.mem.cells a

private theorem noStoreFrame {s t : State} (event : Observation) (same : t.mem = s.mem) :
    CellFrame s t event := fun a _ => congrArg (fun m => m.cells a) same

inductive FramedReplay (base : Address) : State → List Observation → State → Prop where
  | done (s : State) : FramedReplay base s [] s
  | next {s t final : State} {event : Observation} {tail : List Observation}
      (step : Replay base s [event] t) (frame : Preserves s t)
      (cells : CellFrame s t event)
      (rest : FramedReplay base t tail final) : FramedReplay base s (event :: tail) final

theorem FramedReplay.trans {base : Address} {a b c : State} {first second : List Observation}
    (head : FramedReplay base a first b) (tail : FramedReplay base b second c) :
    FramedReplay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next step frame cells _ ih => exact .next step frame cells (ih tail)

theorem FramedReplay.raw {base : Address} {s t : State} {trace : List Observation}
    (run : FramedReplay base s trace t) : Replay base s trace t := by
  induction run with
  | done => exact .done _
  | next step _ _ _ ih => exact step.trans ih

theorem FramedReplay.kept {base : Address} {s t : State} {trace : List Observation}
    (run : FramedReplay base s trace t) : Preserves s t := by
  induction run with
  | done => exact .refl _
  | next _ frame _ _ ih => exact frame.trans ih

theorem Cursor.step {base : Address} {s t : State} {site : Fin 32} {event : Observation}
    (start : Cursor base site s)
    (effect : (program base).evalInst instructions[site.val]! s = t)
    (obs : observe instructions[site.val]! s = event) (frame : Preserves s t)
    (cells : CellFrame s t event) :
    FramedReplay base s [event] t := by
  have step := replay_at site start.loaded start.live start.here effect
  rw [obs] at step
  exact .next step frame cells (.done _)

theorem Cursor.next {base : Address} {s t : State} {a b : Fin 32}
    (start : Cursor base a s) (frame : Preserves s t) (here : t.pc = sitePC base b)
    (image : ImageLoaded base t.mem) : Cursor base b t :=
  ⟨image, here, frame.live.trans start.live⟩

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

theorem site_add (base : Address) (a b : Fin 32) (offset : Address)
    (distance : BitVec.ofNat 64 (4 * a.val) + offset = BitVec.ofNat 64 (4 * b.val)) :
    sitePC base a + offset = sitePC base b := by
  simpa only [sitePC, BitVec.add_assoc] using congrArg (base + ·) distance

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

theorem Cursor.write {base : Address} {s : State} {a b : Fin 32}
    (start : Cursor base a s) (dst : BitVec 5) (value : Address) (read : Option Access)
    (allowed : clobbered dst)
    (effect : (program base).evalInst instructions[a.val]! s =
      writeAt s dst value (sitePC base b))
    (event : observe instructions[a.val]! s = (sitePC base a, read)) :
    let t := writeAt s dst value (sitePC base b)
    FramedReplay base s [(sitePC base a, read)] t ∧ Cursor base b t :=
  ⟨start.step effect event (preserves_write s dst value _ allowed)
      (noStoreFrame _ (write_mem s dst value _)),
    start.next (preserves_write s dst value _ allowed) rfl ((write_mem s dst value _).symm ▸ start.loaded)⟩

theorem Cursor.branch {base : Address} {s : State} {a b : Fin 32}
    (start : Cursor base a s)
    (effect : (program base).evalInst instructions[a.val]! s = s.setPC (sitePC base b))
    (event : observe instructions[a.val]! s = (sitePC base a, none)) :
    let t := s.setPC (sitePC base b)
    FramedReplay base s [(sitePC base a, none)] t ∧ Cursor base b t :=
  ⟨start.step effect event (preserves_pc s _) (noStoreFrame _ rfl), start.next (preserves_pc s _) rfl start.loaded⟩

theorem Cursor.flags {base : Address} {s : State} {a b : Fin 32}
    (start : Cursor base a s) (flags : PState)
    (effect : (program base).evalInst instructions[a.val]! s =
      (s.setPState flags).setPC (sitePC base b))
    (event : observe instructions[a.val]! s = (sitePC base a, none)) :
    let t := (s.setPState flags).setPC (sitePC base b)
    FramedReplay base s [(sitePC base a, none)] t ∧ Cursor base b t :=
  ⟨start.step effect event (preserves_flags s flags _) (noStoreFrame _ rfl), start.next (preserves_flags s flags _) rfl start.loaded⟩

def compare32 (a b : BitVec 64) : PState :=
  (AddWithCarry32 (a.truncate 32) (~~~(b.truncate 32)) true).2

private theorem subtract32 (a b : BitVec 32) : (AddWithCarry32 a (~~~b) true).1 = a - b := by
  change (1#33 + ((~~~b).setWidth 33 + a.setWidth 33)).setWidth 32 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 33), BitVec.setWidth_eq]
  change 1#32 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#32) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem compare32_zero (a b : Address) :
    (compare32 a b).z = decide (a.truncate 32 = b.truncate 32) := by
  change ((AddWithCarry32 (a.truncate 32) (~~~(b.truncate 32)) true).1 == 0#32) = _
  rw [subtract32]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro same
    have added := congrArg (fun v => v + b.truncate 32) same
    change a.truncate 32 - b.truncate 32 + b.truncate 32 = 0#32 + b.truncate 32 at added
    rwa [BitVec.sub_add_cancel, BitVec.zero_add] at added
  · intro same
    simp [same]

theorem eval_compareByte (s : State) (a b : BitVec 5) :
    execInstWithSvc noSyscalls (compareByte a b) s =
      (s.setPState (compare32 (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)))).advancePC := by
  simp [compareByte, execInstWithSvc, evalAddSub, shiftVal, shift32, State.readReg, State.readReg32,
    State.writeReg, State.writeReg64, State.setPState, compare32,
    BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]

theorem eval_compareImm (s : State) (a : BitVec 5) (b : BitVec 12) :
    execInstWithSvc noSyscalls (compareImm a b) s =
      (s.setPState (compare32 (s.readReg64 (.gpr a)) (b.zeroExtend 64))).advancePC := by
  simp [compareImm, execInstWithSvc, evalAddSub, State.readReg, State.readReg32,
    State.writeReg, State.writeReg64, State.setPState, compare32,
    BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]

theorem byte_match (a b : BitVec 8) :
    ((a.zeroExtend 64).truncate 32 = (b.zeroExtend 64).truncate 32) ↔ a = b := by
  constructor
  · intro same
    have eq := congrArg BitVec.toNat same
    apply BitVec.eq_of_toNat_eq
    have h1 := a.isLt
    have h2 := b.isLt
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth] at eq
    omega
  · intro same
    rw [same]

theorem site0 {base : Address} {s : State} (start : Cursor base 0 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 1) + 104#64) 1 = true) :
    let t := writeAt s 3 ((s.mem.read8 (s.readReg64 (.gpr 1) + 104#64)).zeroExtend 64) (sitePC base 1)
    FramedReplay base s [(sitePC base 0, some (Access.read (s.readReg64 (.gpr 1) + 104#64) 1))] t ∧ Cursor base 1 t := by
  apply start.write 3 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr 3) (.Offset (.gpr 1) 104)) s = _
    rw [eval_load8 s 3 1 104 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 0 1 4 (by decide))
  · change (s.pc, some (Access.read (s.readReg64 (.gpr 1) + 104#64) 1)) = _
    rw [start.here]

theorem site1 {base : Address} {s : State} (start : Cursor base 1 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 1) + 105#64) 1 = true) :
    let t := writeAt s 4 ((s.mem.read8 (s.readReg64 (.gpr 1) + 105#64)).zeroExtend 64) (sitePC base 2)
    FramedReplay base s [(sitePC base 1, some (Access.read (s.readReg64 (.gpr 1) + 105#64) 1))] t ∧ Cursor base 2 t := by
  apply start.write 4 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr 4) (.Offset (.gpr 1) 105)) s = _
    rw [eval_load8 s 4 1 105 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 1 2 4 (by decide))
  · change (s.pc, some (Access.read (s.readReg64 (.gpr 1) + 105#64) 1)) = _
    rw [start.here]

theorem site5 {base : Address} {s : State} (start : Cursor base 5 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 0) + 8#64) 8 = true) :
    let t := writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 0) + 8#64)) (sitePC base 6)
    FramedReplay base s [(sitePC base 5, some (Access.read (s.readReg64 (.gpr 0) + 8#64) 8))] t ∧ Cursor base 6 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 8)) s = _
    rw [eval_load64 s 9 0 8 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 5 6 4 (by decide))
  · change (s.pc, some (Access.read (s.readReg64 (.gpr 0) + 8#64) 8)) = _
    rw [start.here]

theorem site6 {base : Address} {s : State} (start : Cursor base 6 s) :
    let t := writeAt s 10 (s.readReg64 (.gpr 9) + 2096#64) (sitePC base 7)
    FramedReplay base s [(sitePC base 6, none)] t ∧ Cursor base 7 t := by
  apply start.write 10 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (add 10 9 2096) s = _
    rw [eval_add s 10 9 2096 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 6 7 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site7 {base : Address} {s : State} (start : Cursor base 7 s) :
    let t := writeAt s 11 442#64 (sitePC base 8)
    FramedReplay base s [(sitePC base 7, none)] t ∧ Cursor base 8 t := by
  apply start.write 11 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (constant 11 442) s = _
    rw [eval_constant s 11 442 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 7 8 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site8 {base : Address} {s : State} (start : Cursor base 8 s) :
    let t := writeAt s 12 0#64 (sitePC base 9)
    FramedReplay base s [(sitePC base 8, none)] t ∧ Cursor base 9 t := by
  apply start.write 12 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (constant 12 0) s = _
    rw [eval_constant s 12 0 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 8 9 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site9 {base : Address} {s : State} (start : Cursor base 9 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 10) + 104#64) 1 = true) :
    let t := writeAt s 9 ((s.mem.read8 (s.readReg64 (.gpr 10) + 104#64)).zeroExtend 64) (sitePC base 10)
    FramedReplay base s [(sitePC base 9, some (Access.read (s.readReg64 (.gpr 10) + 104#64) 1))] t ∧ Cursor base 10 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 104)) s = _
    rw [eval_load8 s 9 10 104 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 9 10 4 (by decide))
  · change (s.pc, some (Access.read (s.readReg64 (.gpr 10) + 104#64) 1)) = _
    rw [start.here]

theorem site12 {base : Address} {s : State} (start : Cursor base 12 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 10) + 105#64) 1 = true) :
    let t := writeAt s 9 ((s.mem.read8 (s.readReg64 (.gpr 10) + 105#64)).zeroExtend 64) (sitePC base 13)
    FramedReplay base s [(sitePC base 12, some (Access.read (s.readReg64 (.gpr 10) + 105#64) 1))] t ∧ Cursor base 13 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 105)) s = _
    rw [eval_load8 s 9 10 105 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 12 13 4 (by decide))
  · change (s.pc, some (Access.read (s.readReg64 (.gpr 10) + 105#64) 1)) = _
    rw [start.here]

theorem site16 {base : Address} {s : State} (start : Cursor base 16 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 10) + 120#64) 8 = true) :
    let t := writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 10) + 120#64)) (sitePC base 17)
    FramedReplay base s [(sitePC base 16, some (Access.read (s.readReg64 (.gpr 10) + 120#64) 8))] t ∧ Cursor base 17 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 120)) s = _
    rw [eval_load64 s 9 10 120 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 16 17 4 (by decide))
  · change (s.pc, some (Access.read (s.readReg64 (.gpr 10) + 120#64) 8)) = _
    rw [start.here]

theorem site17 {base : Address} {s : State} (start : Cursor base 17 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 12) + 120#64) 8 = true) :
    let t := writeAt s 13 (s.mem.read64 (s.readReg64 (.gpr 12) + 120#64)) (sitePC base 18)
    FramedReplay base s [(sitePC base 17, some (Access.read (s.readReg64 (.gpr 12) + 120#64) 8))] t ∧ Cursor base 18 t := by
  apply start.write 13 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 12) 120)) s = _
    rw [eval_load64 s 13 12 120 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 17 18 4 (by decide))
  · change (s.pc, some (Access.read (s.readReg64 (.gpr 12) + 120#64) 8)) = _
    rw [start.here]

theorem site20 {base : Address} {s : State} (start : Cursor base 20 s) :
    let t := writeAt s 12 (s.readReg64 (.gpr 10)) (sitePC base 21)
    FramedReplay base s [(sitePC base 20, none)] t ∧ Cursor base 21 t := by
  apply start.write 12 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (move 12 10) s = _
    rw [eval_move s 12 10 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 20 21 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site21 {base : Address} {s : State} (start : Cursor base 21 s) :
    let t := writeAt s 10 (s.readReg64 (.gpr 10) + 448#64) (sitePC base 22)
    FramedReplay base s [(sitePC base 21, none)] t ∧ Cursor base 22 t := by
  apply start.write 10 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (add 10 10 448) s = _
    rw [eval_add s 10 10 448 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 21 22 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site29 {base : Address} {s : State} (start : Cursor base 29 s)
    (permission : s.mem.canRead (s.readReg64 (.gpr 0) + 24#64) 8 = true) :
    let t := writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 0) + 24#64)) (sitePC base 30)
    FramedReplay base s [(sitePC base 29, some (Access.read (s.readReg64 (.gpr 0) + 24#64) 8))] t ∧ Cursor base 30 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 24)) s = _
    rw [eval_load64 s 9 0 24 (by decide) permission, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 29 30 4 (by decide))
  · change (s.pc, some (Access.read (s.readReg64 (.gpr 0) + 24#64) 8)) = _
    rw [start.here]

theorem site3 {base : Address} {s : State} (start : Cursor base 3 s) :
    let flags := compare32 (s.readReg64 (.gpr 3)) 1#64
    let t := (s.setPState flags).setPC (sitePC base 4)
    FramedReplay base s [(sitePC base 3, none)] t ∧ Cursor base 4 t := by
  apply start.flags
  · change execInstWithSvc noSyscalls (compareImm 3 1) s = _
    rw [eval_compareImm]
    change (s.setPState _).setPC (s.pc + 4#64) = _
    rw [start.here, site_add base 3 4 4#64 (by decide)]
    rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site10 {base : Address} {s : State} (start : Cursor base 10 s) :
    let flags := compare32 (s.readReg64 (.gpr 9)) 2#64
    let t := (s.setPState flags).setPC (sitePC base 11)
    FramedReplay base s [(sitePC base 10, none)] t ∧ Cursor base 11 t := by
  apply start.flags
  · change execInstWithSvc noSyscalls (compareImm 9 2) s = _
    rw [eval_compareImm]
    change (s.setPState _).setPC (s.pc + 4#64) = _
    rw [start.here, site_add base 10 11 4#64 (by decide)]
    rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site13 {base : Address} {s : State} (start : Cursor base 13 s) :
    let flags := compare32 (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 4))
    let t := (s.setPState flags).setPC (sitePC base 14)
    FramedReplay base s [(sitePC base 13, none)] t ∧ Cursor base 14 t := by
  apply start.flags
  · change execInstWithSvc noSyscalls (compareByte 9 4) s = _
    rw [eval_compareByte]
    change (s.setPState _).setPC (s.pc + 4#64) = _
    rw [start.here, site_add base 13 14 4#64 (by decide)]
  · change (s.pc, none) = _
    rw [start.here]

theorem site18 {base : Address} {s : State} (start : Cursor base 18 s) :
    let flags := compareFlags (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 13))
    let t := (s.setPState flags).setPC (sitePC base 19)
    FramedReplay base s [(sitePC base 18, none)] t ∧ Cursor base 19 t := by
  apply start.flags
  · change execInstWithSvc noSyscalls (compare 9 13) s = _
    rw [eval_compare]
    change (s.setPState _).setPC (s.pc + 4#64) = _
    rw [start.here, site_add base 18 19 4#64 (by decide)]
  · change (s.pc, none) = _
    rw [start.here]

theorem site4 {base : Address} {s : State} (start : Cursor base 4 s) :
    let target : Fin 32 := if !s.pstate.z then 31 else 5
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 4, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if !s.pstate.z then s.setPC (s.pc + 108#64) else s.setPC (s.pc + 4#64)) = _
    rw [start.here, site_add base 4 31 108#64 (by decide),
      site_add base 4 5 4#64 (by decide)]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site11 {base : Address} {s : State} (start : Cursor base 11 s) :
    let target : Fin 32 := if !s.pstate.z then 21 else 12
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 11, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if !s.pstate.z then s.setPC (s.pc + 40#64) else s.setPC (s.pc + 4#64)) = _
    rw [start.here, site_add base 11 21 40#64 (by decide),
      site_add base 11 12 4#64 (by decide)]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site14 {base : Address} {s : State} (start : Cursor base 14 s) :
    let target : Fin 32 := if !s.pstate.z then 21 else 15
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 14, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if !s.pstate.z then s.setPC (s.pc + 28#64) else s.setPC (s.pc + 4#64)) = _
    rw [start.here, site_add base 14 21 28#64 (by decide),
      site_add base 14 15 4#64 (by decide)]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site15 {base : Address} {s : State} (start : Cursor base 15 s) :
    let target : Fin 32 := if s.readReg64 (.gpr 12) == 0 then 20 else 16
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 15, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if s.readReg64 (.gpr 12) == 0 then s.setPC (s.pc + 20#64) else s.setPC (s.pc + 4#64)) = _
    rw [start.here, site_add base 15 20 20#64 (by decide),
      site_add base 15 16 4#64 (by decide)]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site19 {base : Address} {s : State} (start : Cursor base 19 s) :
    let target : Fin 32 := if !s.pstate.c then 21 else 20
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 19, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if !s.pstate.c then s.setPC (s.pc + 8#64) else s.setPC (s.pc + 4#64)) = _
    rw [start.here, site_add base 19 21 8#64 (by decide),
      site_add base 19 20 4#64 (by decide)]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site23 {base : Address} {s : State} (start : Cursor base 23 s) :
    let target : Fin 32 := if !s.pstate.z then 9 else 24
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 23, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if !s.pstate.z then s.setPC (s.pc + (-56#64)) else s.setPC (s.pc + 4#64)) = _
    rw [start.here, site_add base 23 9 (-56#64) (by decide),
      site_add base 23 24 4#64 (by decide)]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site24 {base : Address} {s : State} (start : Cursor base 24 s) :
    let target : Fin 32 := if s.readReg64 (.gpr 12) == 0 then 31 else 25
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 24, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if s.readReg64 (.gpr 12) == 0 then s.setPC (s.pc + 28#64) else s.setPC (s.pc + 4#64)) = _
    rw [start.here, site_add base 24 31 28#64 (by decide),
      site_add base 24 25 4#64 (by decide)]
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site31 {base : Address} {s : State} (start : Cursor base 31 s) :
    FramedReplay base s [(sitePC base 31, none)] (s.setPC (s.readReg64 (.gpr 30))) := by
  refine start.step rfl ?_ (preserves_pc s _) (noStoreFrame _ rfl)
  change (s.pc, none) = _
  rw [start.here]

private theorem subtract (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem site22 {base : Address} {s : State} (start : Cursor base 22 s) :
    let counter := s.readReg64 (.gpr 11)
    let flags := compareFlags counter (1#64)
    let t := (writeAt s 11 (counter - 1) (sitePC base 23)).setPState flags
    FramedReplay base s [(sitePC base 22, none)] t ∧ Cursor base 23 t := by
  dsimp only
  have frame : Preserves s ((writeAt s 11 (s.readReg64 (.gpr 11) - 1)
      (sitePC base 23)).setPState (compareFlags (s.readReg64 (.gpr 11)) 1)) :=
    (preserves_write s 11 _ _ (by unfold clobbered; decide)).trans
      (preserves_flags _ _ _)
  refine ⟨start.step ?_ ?_ frame
    (noStoreFrame _ (write_mem s 11 (s.readReg64 (.gpr 11) - 1) (sitePC base 23))), start.next frame rfl (by exact start.loaded)⟩
  · change ((s.writeReg64 (.gpr 11)
        (AddWithCarry64 (s.readReg64 (.gpr 11)) (~~~1#64) true).1).setPState
          (compareFlags (s.readReg64 (.gpr 11)) 1)).setPC (s.pc + 4#64) = _
    rw [subtract, start.here, site_add base 22 23 4#64 (by decide)]
    rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site25 {base : Address} {s : State} (start : Cursor base 25 s) :
    let t := writeAt s 9 1#64 (sitePC base 26)
    FramedReplay base s [(sitePC base 25, none)] t ∧ Cursor base 26 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change writeAt s 9 1#64 (s.pc + 4#64) = _
    rw [start.here, site_add base 25 26 4#64 (by decide)]
  · change (s.pc, none) = _
    rw [start.here]

def setMemoryAt (s : State) (mem : Memory) (pc : Address) : State := (s.setMem mem).setPC pc

theorem Cursor.store {base : Address} {s : State} {a b : Fin 32}
    (start : Cursor base a s) (memory : Memory) (address : Address) (width : Nat)
    (image : ImageLoaded base memory)
    (effect : (program base).evalInst instructions[a.val]! s = setMemoryAt s memory (sitePC base b))
    (event : observe instructions[a.val]! s = (sitePC base a, some (Access.write address width)))
    (cells : ∀ a, (∀ i < width, a ≠ address + BitVec.ofNat 64 i) → memory.cells a = s.mem.cells a) :
    let t := setMemoryAt s memory (sitePC base b)
    FramedReplay base s [(sitePC base a, some (Access.write address width))] t ∧ Cursor base b t := by
  have frame := preserves_store s memory (sitePC base b)
  exact ⟨start.step effect event frame cells, start.next frame rfl image⟩

theorem site2 {base : Address} {s : State} (start : Cursor base 2 s)
    (granted : s.mem.canWrite (s.readReg64 (.gpr 1) + 104#64) 1 = true)
    (image : ImageLoaded base (s.mem.write8 (s.readReg64 (.gpr 1) + 104#64) (0#8))) :
    let t := setMemoryAt s (s.mem.write8 (s.readReg64 (.gpr 1) + 104#64) (0#8)) (sitePC base 3)
    FramedReplay base s [(sitePC base 2, some (Access.write (s.readReg64 (.gpr 1) + 104#64) 1))] t ∧ Cursor base 3 t := by
  apply start.store _ _ _ image
  · change execInstWithSvc noSyscalls (.str .B8 .xzr (.Offset (.gpr 1) 104)) s = _
    change s.mem.canWrite (s.regs.read 1#5 + 104#64) 1 = true at granted
    simp [execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      MemWidth.bytes, Memory.writeSized, State.readReg64, State.advancePC, State.setMem, State.setPC, setMemoryAt, granted,
      start.here, site_add base 2 3 4#64 (by decide)]
  · change (s.pc, some (Access.write (s.readReg64 (.gpr 1) + 104#64) 1)) = _
    rw [start.here]
  · intro a outside
    apply write8_cell_other
    simpa only [BitVec.add_zero] using outside 0 (by decide)

theorem site26 {base : Address} {s : State} (start : Cursor base 26 s)
    (granted : s.mem.canWrite (s.readReg64 (.gpr 12) + 104#64) 1 = true)
    (image : ImageLoaded base (s.mem.write8 (s.readReg64 (.gpr 12) + 104#64) ((s.readReg64 (.gpr 9)).truncate 8))) :
    let t := setMemoryAt s (s.mem.write8 (s.readReg64 (.gpr 12) + 104#64) ((s.readReg64 (.gpr 9)).truncate 8)) (sitePC base 27)
    FramedReplay base s [(sitePC base 26, some (Access.write (s.readReg64 (.gpr 12) + 104#64) 1))] t ∧ Cursor base 27 t := by
  apply start.store _ _ _ image
  · change execInstWithSvc noSyscalls (.str .B8 (.gpr 9) (.Offset (.gpr 12) 104)) s = _
    change s.mem.canWrite (s.regs.read 12#5 + 104#64) 1 = true at granted
    simp [execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      MemWidth.bytes, Memory.writeSized, State.readReg64, State.advancePC, State.setMem, State.setPC, setMemoryAt, granted,
      start.here, site_add base 26 27 4#64 (by decide)]
  · change (s.pc, some (Access.write (s.readReg64 (.gpr 12) + 104#64) 1)) = _
    rw [start.here]
  · intro a outside
    apply write8_cell_other
    simpa only [BitVec.add_zero] using outside 0 (by decide)

theorem site27 {base : Address} {s : State} (start : Cursor base 27 s)
    (granted : s.mem.canWrite (s.readReg64 (.gpr 12) + 106#64) 1 = true)
    (image : ImageLoaded base (s.mem.write8 (s.readReg64 (.gpr 12) + 106#64) (0#8))) :
    let t := setMemoryAt s (s.mem.write8 (s.readReg64 (.gpr 12) + 106#64) (0#8)) (sitePC base 28)
    FramedReplay base s [(sitePC base 27, some (Access.write (s.readReg64 (.gpr 12) + 106#64) 1))] t ∧ Cursor base 28 t := by
  apply start.store _ _ _ image
  · change execInstWithSvc noSyscalls (.str .B8 .xzr (.Offset (.gpr 12) 106)) s = _
    change s.mem.canWrite (s.regs.read 12#5 + 106#64) 1 = true at granted
    simp [execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      MemWidth.bytes, Memory.writeSized, State.readReg64, State.advancePC, State.setMem, State.setPC, setMemoryAt, granted,
      start.here, site_add base 27 28 4#64 (by decide)]
  · change (s.pc, some (Access.write (s.readReg64 (.gpr 12) + 106#64) 1)) = _
    rw [start.here]
  · intro a outside
    apply write8_cell_other
    simpa only [BitVec.add_zero] using outside 0 (by decide)

theorem site28 {base : Address} {s : State} (start : Cursor base 28 s)
    (granted : s.mem.canWrite (s.readReg64 (.gpr 12) + 107#64) 1 = true)
    (image : ImageLoaded base (s.mem.write8 (s.readReg64 (.gpr 12) + 107#64) (0#8))) :
    let t := setMemoryAt s (s.mem.write8 (s.readReg64 (.gpr 12) + 107#64) (0#8)) (sitePC base 29)
    FramedReplay base s [(sitePC base 28, some (Access.write (s.readReg64 (.gpr 12) + 107#64) 1))] t ∧ Cursor base 29 t := by
  apply start.store _ _ _ image
  · change execInstWithSvc noSyscalls (.str .B8 .xzr (.Offset (.gpr 12) 107)) s = _
    change s.mem.canWrite (s.regs.read 12#5 + 107#64) 1 = true at granted
    simp [execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      MemWidth.bytes, Memory.writeSized, State.readReg64, State.advancePC, State.setMem, State.setPC, setMemoryAt, granted,
      start.here, site_add base 28 29 4#64 (by decide)]
  · change (s.pc, some (Access.write (s.readReg64 (.gpr 12) + 107#64) 1)) = _
    rw [start.here]
  · intro a outside
    apply write8_cell_other
    simpa only [BitVec.add_zero] using outside 0 (by decide)

theorem site30 {base : Address} {s : State} (start : Cursor base 30 s)
    (granted : s.mem.canWrite (s.readReg64 (.gpr 12) + 128#64) 8 = true)
    (image : ImageLoaded base (s.mem.write64 (s.readReg64 (.gpr 12) + 128#64) (s.readReg64 (.gpr 9)))) :
    let t := setMemoryAt s (s.mem.write64 (s.readReg64 (.gpr 12) + 128#64) (s.readReg64 (.gpr 9))) (sitePC base 31)
    FramedReplay base s [(sitePC base 30, some (Access.write (s.readReg64 (.gpr 12) + 128#64) 8))] t ∧ Cursor base 31 t := by
  apply start.store _ _ _ image
  · change execInstWithSvc noSyscalls (.str .X64 (.gpr 9) (.Offset (.gpr 12) 128)) s = _
    change s.mem.canWrite (s.regs.read 12#5 + 128#64) 8 = true at granted
    simp [execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      MemWidth.bytes, Memory.writeSized, State.readReg64, State.advancePC, State.setMem, State.setPC, setMemoryAt, granted,
      start.here, site_add base 30 31 4#64 (by decide)]
  · change (s.pc, some (Access.write (s.readReg64 (.gpr 12) + 128#64) 8)) = _
    rw [start.here]
  · exact fun a outside => write64_cell_other s.mem _ a _ outside

end Discv5.Model.NodeRemove.ARM64
