import Models.Discv5ByteEqualARM64
import Proofs.Discv5ByteEqual

namespace Discv5.Model.ByteEqual.ARM64

open Arm64

theorem decode_image : Image.arm64Words.map decode = instructions.map some := by
  decide +kernel

theorem setup_effect (s : State) :
    execute [setup] s = (s.writeReg64 (.gpr 4) 0).advancePC := by
  simp [execute, setup, execInstWithSvc, execMoveWide, State.writeReg]

theorem guard_effect (s : State) :
    execute [guard] s =
      if s.readReg64 (.gpr 2) = 0 then s.setPC (s.pc + 28) else s.advancePC := by
  simp [execute, guard, execInstWithSvc, State.readReg]

private theorem subtract_model (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, ite_true, BitVec.truncate_eq_setWidth]
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  rw [BitVec.setWidth_setWidth (by decide), BitVec.setWidth_setWidth (by decide)]
  simp only [BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  change 1#64 + (~~~y + x) = x + (~~~y + 1#64)
  ac_rfl

theorem body_effect (s : State)
    (readA : s.mem.canRead (s.regs.read 0#5) 1 = true)
    (readB : s.mem.canRead (s.regs.read 1#5) 1 = true) :
    let a := s.regs.read 0
    let b := s.regs.read 1
    let right := s.mem.read8 b
    let difference := ((s.mem.read8 a) ^^^ right).zeroExtend 64
    let regsA := (s.regs.write 0 (a + 1)).write 3 ((s.mem.read8 a).zeroExtend 64)
    let regsB := (regsA.write 1 (b + 1)).write 5 (right.zeroExtend 64)
    let regsDiff := (regsB.write 3 difference).write 4 (s.regs.read 4 ||| difference)
    execute body s =
      { s with regs := regsDiff.write 2 (s.regs.read 2 - 1), pc := s.pc - 4#64 } := by
  simp only [RegFile.read] at readA readB
  have decrement :
      (AddWithCarry64 (s.regs.regs 2#5) 0xfffffffffffffffe#64 true).1 =
        s.regs.regs 2#5 - 1#64 :=
    subtract_model (s.regs.regs 2#5) 1#64
  simp [body, execute, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg, State.readReg64, State.readReg32, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, RegFile.write, RegFile.read,
    evalLogical, evalAddSub, decrement, shiftVal, shift32, shift64,
    MemWidth.bytes, Memory.readSized, readA, readB, BitVec.add_assoc, BitVec.sub_eq_add_neg]

theorem finish_effect (s : State) :
    let final := execute finish s
    final.readReg64 (.gpr 0) = (if s.readReg64 (.gpr 4) = 0 then 1 else 0) ∧
      final.pc = s.readReg64 (.gpr 30) ∧
      final.mem = s.mem ∧ final.sp = s.sp ∧ final.status = s.status := by
  have compareResult :
      (AddWithCarry64 (s.regs.read 4#5) (~~~0#64) true).2.z =
        (s.regs.read 4#5 == 0#64) := by
    change ((AddWithCarry64 (s.regs.read 4#5) (~~~0#64) true).1 == 0#64) = _
    rw [subtract_model, BitVec.sub_zero]
  simp [finish, execute, execInstWithSvc, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.setPC, State.advancePC, State.setPState,
    RegFile.write, RegFile.read, evalAddSub, ConditionHolds, RegFile.read] at compareResult ⊢
  simp [compareResult]

private theorem execute_guard_cons (block : List Instr) (s : State) :
    execute (guard :: block) s = execute block (execute [guard] s) := rfl

private theorem address_next (base : BitVec 64) (i : Nat) :
    base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
  rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]

private theorem extend8_eq_iff (a b : BitVec 8) :
    a.setWidth 64 = b.setWidth 64 ↔ a = b := by
  constructor
  · intro equal
    have truncated := congrArg (fun word : BitVec 64 => word.setWidth 8) equal
    simpa [BitVec.setWidth_setWidth (by decide : ¬ (64 < 8 ∧ 64 < 8))] using truncated
  · intro equal
    exact congrArg (BitVec.setWidth 64) equal

private theorem iteration_effect (s : State) (n : Nat)
    (counter : (s.regs.read 2#5).toNat = n + 1)
    (readA : readable s.mem (s.regs.read 0#5) (n + 1))
    (readB : readable s.mem (s.regs.read 1#5) (n + 1)) :
    let next := execute (guard :: body) s
    next.mem = s.mem ∧ next.sp = s.sp ∧ next.status = s.status ∧
      next.regs.read 30#5 = s.regs.read 30#5 ∧
      next.regs.read 0#5 = s.regs.read 0#5 + 1#64 ∧
      next.regs.read 1#5 = s.regs.read 1#5 + 1#64 ∧
      (next.regs.read 2#5).toNat = n ∧
      (next.regs.read 4#5 = 0#64 ↔
        s.regs.read 4#5 = 0#64 ∧ s.mem.read8 (s.regs.read 0#5) = s.mem.read8 (s.regs.read 1#5)) := by
  have nonempty : s.regs.read 2#5 ≠ 0#64 := by
    intro zero
    rw [zero] at counter
    exact Nat.succ_ne_zero n counter.symm
  have left : s.mem.canRead (s.regs.read 0#5) 1 = true := by simpa using readA 0 (by omega)
  have right : s.mem.canRead (s.regs.read 1#5) 1 = true := by simpa using readB 0 (by omega)
  have decrement : (s.regs.read 2#5 - 1#64).toNat = n := by
    rw [BitVec.toNat_sub_of_le]
    · simp [counter]
    · simp [BitVec.le_def, counter]
  dsimp only
  rw [execute_guard_cons, guard_effect]
  change s.readReg64 (.gpr 2) ≠ 0 at nonempty
  rw [if_neg nonempty, body_effect s.advancePC left right]
  have decremented : (18446744073709551615 + (s.regs.regs 2#5).toNat) % 2 ^ 64 = n := by
    simpa [RegFile.read] using decrement
  simp [State.advancePC, RegFile.write, RegFile.read, BitVec.or_eq_zero_iff,
    BitVec.xor_eq_zero_iff, extend8_eq_iff, decremented]

theorem executeLoop_effect (s : State) (n : Nat)
    (counter : (s.regs.read 2#5).toNat = n)
    (readA : readable s.mem (s.regs.read 0#5) n)
    (readB : readable s.mem (s.regs.read 1#5) n) :
    letI := Classical.propDecidable
    let final := executeLoop n s
    final.regs.read 0#5 =
      (if s.regs.read 4#5 = 0#64 ∧ sameBytes s.mem (s.regs.read 0#5) (s.regs.read 1#5) n
        then 1 else 0) ∧
      final.pc = s.regs.read 30#5 ∧ final.mem = s.mem ∧
      final.sp = s.sp ∧ final.status = s.status := by
  classical
  induction n generalizing s with
  | zero =>
    have zero : s.readReg64 (.gpr 2) = 0 := by
      apply BitVec.eq_of_toNat_eq
      exact counter
    have final := finish_effect (s.setPC (s.pc + 28#64))
    rw [executeLoop, execute_guard_cons, guard_effect, if_pos zero]
    simpa [sameBytes, State.setPC, State.readReg64] using final
  | succ n ih =>
    let next := execute (guard :: body) s
    obtain ⟨memory, stack, status, link, left, right, smaller, clear⟩ :=
      iteration_effect s n counter readA readB
    change next.mem = _ at memory
    change next.regs.read 0#5 = _ at left
    change next.regs.read 1#5 = _ at right
    have readableTail (p : BitVec 64) (entry : readable s.mem p (n + 1)) :
        readable s.mem (p + 1#64) n := by
      intro i bound
      rw [address_next]
      exact entry (i + 1) (by omega)
    have leftTail : readable next.mem (next.regs.read 0#5) n := by
      rw [memory, left]
      exact readableTail _ readA
    have rightTail : readable next.mem (next.regs.read 1#5) n := by
      rw [memory, right]
      exact readableTail _ readB
    obtain ⟨value, returned, unchanged, stackUnchanged, statusUnchanged⟩ :=
      ih next smaller leftTail rightTail
    change (executeLoop n next).regs.read 0#5 = _ ∧ _
    change next.regs.read 4#5 = 0#64 ↔ _ at clear
    rw [memory, left, right, clear] at value
    refine ⟨value.trans ?_, returned.trans link, unchanged.trans memory,
      stackUnchanged.trans stack, statusUnchanged.trans status⟩
    have tailEquivalence :
        (s.regs.read 4#5 = 0#64 ∧ s.mem.read8 (s.regs.read 0#5) = s.mem.read8 (s.regs.read 1#5)) ∧
          sameBytes s.mem (s.regs.read 0#5 + 1#64) (s.regs.read 1#5 + 1#64) n ↔
        s.regs.read 4#5 = 0#64 ∧ sameBytes s.mem (s.regs.read 0#5) (s.regs.read 1#5) (n + 1) := by
      constructor
      · rintro ⟨⟨accumulator, head⟩, tail⟩
        refine ⟨accumulator, fun i bound => ?_⟩
        cases i with
        | zero => simpa using head
        | succ i =>
          have item := tail i (by omega)
          simpa only [address_next] using item
      · rintro ⟨accumulator, all⟩
        refine ⟨⟨accumulator, ?_⟩, fun i bound => ?_⟩
        · simpa using all 0 (by omega)
        · simpa only [address_next] using all (i + 1) (by omega)
    simp [tailEquivalence]

/-- Result and frame of the decoded ARM64 schedule. Image loading and individual
instruction fetch are checked below. This theorem alone does not establish a full
small-step run of the image. -/
theorem executeCall_effect (s : State)
    (readA : readable s.mem (s.regs.read 0#5) (s.regs.read 2#5).toNat)
    (readB : readable s.mem (s.regs.read 1#5) (s.regs.read 2#5).toNat) :
    let count := (s.regs.read 2#5).toNat
    let final := executeCall s
    final.regs.read 0#5 =
      Reference.byteEqual
        (fun i => s.mem.read8 (s.regs.read 0#5 + BitVec.ofNat 64 i))
        (fun i => s.mem.read8 (s.regs.read 1#5 + BitVec.ofNat 64 i)) count ∧
      final.pc = s.regs.read 30#5 ∧ final.mem = s.mem ∧
      final.sp = s.sp ∧ final.status = s.status := by
  classical
  let entry := (s.writeReg64 (.gpr 4) 0).advancePC
  have count : (entry.regs.read 2#5).toNat = (s.regs.read 2#5).toNat := rfl
  have left : entry.regs.read 0#5 = s.regs.read 0#5 := rfl
  have right : entry.regs.read 1#5 = s.regs.read 1#5 := rfl
  have initialDifference : entry.regs.read 4#5 = 0#64 := rfl
  rw [executeCall, setup_effect]
  simpa only [left, right, initialDifference, true_and, sameBytes, Reference.byteEqual,
    List.all_eq_true, List.mem_range, beq_iff_eq] using executeLoop_effect entry _ count readA readB

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : ImageLoaded base memory) (index : Nat) (bound : index < Image.arm64Words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * index)) =
      some instructions[index]! := by
  obtain ⟨aligned, executable, contents⟩ := loaded index bound
  have instructionBound : index < instructions.length := by
    change index < 11
    exact bound
  have decoded := congrArg (fun sequence : List (Option Instr) => sequence[index]?) decode_image
  simp only [List.getElem?_map, List.getElem?_eq_getElem bound,
    List.getElem?_eq_getElem instructionBound, Option.map_some] at decoded
  have codeWord : decode Image.arm64Words[index]! = some instructions[index]! := by
    simpa [getElem!_pos, bound, instructionBound] using Option.some.inj decoded
  have noHook : (program base).externAt? (base + BitVec.ofNat 64 (4 * index)) = none := rfl
  simp only [Program.fetchMem, noHook, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, executable, Bool.not_true, contents, codeWord]

theorem step_instruction {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (index : Nat) (bound : index < Image.arm64Words.length)
    (atInstruction : s.pc = base + BitVec.ofNat 64 (4 * index)) :
    Step (program base) s ((program base).evalInst instructions[index]! s) :=
  .exec running (atInstruction.symm ▸ fetch_instruction loaded index bound)

end Discv5.Model.ByteEqual.ARM64
