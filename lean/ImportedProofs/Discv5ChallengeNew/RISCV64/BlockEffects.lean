import ImportedProofs.Discv5ChallengeNew.RISCV64.Linear

namespace Discv5.ChallengeNew.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Random.RISCV64 (projectedInstruction)
open Discv5.Reseed.RISCV64 (saveLocations wordsInstr wordFold saveWordSequence run_cons)

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def prologueOps : List Instruction :=
  [⟨.addi 2 2 (-112), 2⟩, ⟨.store .double 1 2 0, 2⟩, ⟨.store .double 8 2 8, 2⟩,
   ⟨.store .double 9 2 16, 2⟩, ⟨.store .double 18 2 24, 2⟩, ⟨.store .double 19 2 32, 2⟩,
   ⟨.store .double 20 2 40, 2⟩, ⟨.store .double 21 2 48, 2⟩, ⟨.store .double 22 2 56, 2⟩,
   ⟨.store .double 23 2 64, 2⟩, ⟨.store .double 24 2 72, 2⟩, ⟨.store .double 25 2 80, 2⟩,
   ⟨.store .double 26 2 88, 2⟩, ⟨.store .double 27 2 96, 2⟩, ⟨.add 26 0 10, 2⟩,
   ⟨.add 9 0 11, 2⟩, ⟨.load .double 19 26 8, 4⟩, ⟨.addi 20 26 136, 4⟩,
   ⟨.add 10 0 9, 2⟩, ⟨.addi 11 20 40, 4⟩, ⟨.addi 12 0 32, 4⟩]

theorem prologue_instructions :
    prologueBlock.filterMap projectedInstruction = prologueOps := by
  decide +kernel

def endpointOps : List Instruction :=
  [⟨.addi 10 9 32, 4⟩, ⟨.addi 11 26 32, 4⟩, ⟨.addi 12 0 32, 4⟩]

theorem endpoint_instructions :
    endpointBlock.filterMap projectedInstruction = endpointOps := by
  decide +kernel

def clockOps : List Instruction :=
  [⟨.load .double 5 26 24, 4⟩, ⟨.addi 5 5 1, 2⟩, ⟨.store .double 5 9 64, 4⟩,
   ⟨.add 10 0 19, 2⟩, ⟨.addi 11 9 72, 4⟩, ⟨.addi 12 0 16, 2⟩]

theorem clock_instructions :
    clockBlock.filterMap projectedInstruction = clockOps := by
  decide +kernel

def protocolDestinationOps : List Instruction :=
  [⟨.addi 10 9 88, 4⟩]

theorem protocolDestination_instructions :
    protocolDestinationBlock.filterMap projectedInstruction = protocolDestinationOps := by
  decide +kernel

def protocolSourceOps : List Instruction :=
  [⟨.addi 11 11 (-872), 4⟩, ⟨.addi 12 0 6, 2⟩]

theorem protocolSource_instructions :
    protocolSourceBlock.filterMap projectedInstruction = protocolSourceOps := by
  decide +kernel

def nonceOps : List Instruction :=
  [⟨.store .byte 0 10 0, 4⟩, ⟨.addi 5 0 1, 2⟩, ⟨.store .byte 5 10 1, 4⟩,
   ⟨.addi 5 0 1, 2⟩, ⟨.store .byte 5 10 2, 4⟩, ⟨.addi 10 10 3, 2⟩,
   ⟨.addi 11 20 16, 4⟩, ⟨.addi 12 0 12, 2⟩]

theorem nonce_instructions :
    nonceBlock.filterMap projectedInstruction = nonceOps := by
  decide +kernel

def idNonceOps : List Instruction :=
  [⟨.store .byte 0 10 0, 4⟩, ⟨.addi 5 0 24, 2⟩, ⟨.store .byte 5 10 1, 4⟩,
   ⟨.addi 18 10 2, 4⟩, ⟨.add 10 0 19, 2⟩, ⟨.add 11 0 18, 2⟩,
   ⟨.addi 12 0 16, 2⟩]

theorem idNonce_instructions :
    idNonceBlock.filterMap projectedInstruction = idNonceOps := by
  decide +kernel

def findOps : List Instruction :=
  [⟨.add 10 0 26, 2⟩, ⟨.addi 11 20 40, 4⟩]

theorem find_instructions :
    findBlock.filterMap projectedInstruction = findOps := by
  decide +kernel

def sequenceOps : List Instruction :=
  [⟨.add 11 0 10, 2⟩, ⟨.addi 10 18 16, 4⟩, ⟨.addi 12 0 8, 2⟩]

theorem sequence_instructions :
    sequenceBlock.filterMap projectedInstruction = sequenceOps := by
  decide +kernel

def restoreOps : List Instruction :=
  [⟨.load .double 1 2 0, 2⟩, ⟨.load .double 8 2 8, 2⟩, ⟨.load .double 9 2 16, 2⟩,
   ⟨.load .double 18 2 24, 2⟩, ⟨.load .double 19 2 32, 2⟩, ⟨.load .double 20 2 40, 2⟩,
   ⟨.load .double 21 2 48, 2⟩, ⟨.load .double 22 2 56, 2⟩, ⟨.load .double 23 2 64, 2⟩,
   ⟨.load .double 24 2 72, 2⟩, ⟨.load .double 25 2 80, 2⟩, ⟨.load .double 26 2 88, 2⟩,
   ⟨.load .double 27 2 96, 2⟩, ⟨.addi 2 2 112, 2⟩]

theorem restore_instructions :
    restoreBlock.filterMap projectedInstruction = restoreOps := by
  decide +kernel

def frame (s : CPU) : Addr := s.reg 2 + (-112 : Addr)

def savePrefix : List Instruction :=
  (⟨.addi 2 2 (-112), 2⟩ : Instruction) :: saveLocations.map wordsInstr

def setupOps : List Instruction :=
  [⟨.add 26 0 10, 2⟩, ⟨.add 9 0 11, 2⟩, ⟨.load .double 19 26 8, 4⟩,
   ⟨.addi 20 26 136, 4⟩, ⟨.add 10 0 9, 2⟩, ⟨.addi 11 20 40, 4⟩, ⟨.addi 12 0 32, 4⟩]

theorem prologue_parts : prologueOps = savePrefix ++ setupOps := by
  decide +kernel

def savedMemory (s : CPU) : Memory :=
  saveLocations.foldl (wordFold (frame s) s.reg) s.mem

theorem save_effect (s : CPU) :
    run savePrefix s =
      { (s.put 2 (frame s)) with pc := s.pc + 28#64, mem := savedMemory s } := by
  unfold savePrefix
  rw [run_cons, saveWordSequence]
  let shifted := (⟨.addi 2 2 (-112), 2⟩ : Instruction).step s
  have sp : shifted.reg 2 = frame s := by simp [shifted, Instruction.step, frame]
  change { shifted with
    pc := shifted.pc + BitVec.ofNat 64 (2 * saveLocations.length)
    mem := saveLocations.foldl (wordFold (shifted.reg 2) shifted.reg) shifted.mem } = _
  rw [sp]
  have kept (loc : Reg × Nat) (member : loc ∈ saveLocations) :
      shifted.reg loc.1 = s.reg loc.1 := by
    have neq : loc.1 ≠ 2#5 := by
      simp only [saveLocations, Discv5.Reseed.RISCV64.savedRegisters, List.zipIdx_cons,
        List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
      repeat' rcases member with rfl | member
      all_goals decide +kernel
    simp only [shifted, Instruction.step, reg_put, reg_advance]
    split
    · rename_i zero
      rw [zero]
      exact (reg_zero s).symm
    · exact if_neg (show loc.1 ≠ (2 : Reg) from neq)
  have foldSame (xs : List (Reg × Nat)) (member : ∀ loc ∈ xs, loc ∈ saveLocations) (m : Memory) :
      xs.foldl (wordFold (frame s) shifted.reg) m =
        xs.foldl (wordFold (frame s) s.reg) m := by
    induction xs generalizing m with
    | nil => rfl
    | cons loc xs ih =>
      simp only [List.foldl_cons, wordFold, kept _ (member _ List.mem_cons_self)]
      exact ih (fun q hq => member q (List.mem_cons_of_mem _ hq)) _
  rw [foldSame saveLocations (fun _ h => h)]
  have pc : shifted.pc + BitVec.ofNat 64 (2 * saveLocations.length) = s.pc + 28#64 := by
    change (s.pc + 2#64) + 26#64 = _
    rw [BitVec.add_assoc]
    rfl
  have regs : shifted.regs = (s.put 2 (frame s)).regs := rfl
  have mem : shifted.mem = s.mem := rfl
  rw [pc, mem]
  exact congrArg (fun r => (⟨s.pc+28#64,r,savedMemory s⟩ : CPU)) regs

set_option linter.unusedSimpArgs false in
theorem setup_effect (s : CPU) :
    (run setupOps s).reg 2 = s.reg 2 ∧
    (run setupOps s).reg 9 = s.reg 11 ∧
    (run setupOps s).reg 10 = s.reg 11 ∧
    (run setupOps s).reg 11 = s.reg 10 + 176 ∧
    (run setupOps s).reg 12 = 32 ∧
    (run setupOps s).reg 19 = s.mem.read64 (s.reg 10 + 8) ∧
    (run setupOps s).reg 20 = s.reg 10 + 136 ∧
    (run setupOps s).reg 26 = s.reg 10 ∧ (run setupOps s).mem = s.mem := by
  simp (config := {decide := true}) [setupOps, run, Instruction.step, reg_advance,
    reg_put, reg_zero, reg_write, memory_put, memory_advance, Width.load, BitVec.add_assoc,
    show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add]
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp [zero]

theorem prologue_effect (s : CPU) :
    (run prologueOps s).reg 2 = frame s ∧
    (run prologueOps s).reg 9 = s.reg 11 ∧
    (run prologueOps s).reg 10 = s.reg 11 ∧
    (run prologueOps s).reg 11 = s.reg 10 + 176 ∧
    (run prologueOps s).reg 12 = 32 ∧
    (run prologueOps s).reg 19 = (savedMemory s).read64 (s.reg 10 + 8) ∧
    (run prologueOps s).reg 20 = s.reg 10 + 136 ∧
    (run prologueOps s).reg 26 = s.reg 10 ∧ (run prologueOps s).mem = savedMemory s := by
  rw [prologue_parts, Crypto.RISCV64.run_append, save_effect]
  let pushed : CPU := { (s.put 2 (frame s)) with pc := s.pc + 28#64, mem := savedMemory s }
  have regs (r : Reg) : pushed.reg r = (s.put 2 (frame s)).reg r := rfl
  have mem : pushed.mem = savedMemory s := rfl
  have sp : pushed.reg 2 = frame s := by rw [regs]; simp (config := {decide := true}) only [reg_put, if_false, if_true]
  have r10 : pushed.reg 10 = s.reg 10 := by rw [regs]; simp (config := {decide := true}) only [reg_put, if_false]
  have r11 : pushed.reg 11 = s.reg 11 := by rw [regs]; simp (config := {decide := true}) only [reg_put, if_false]
  have effects := setup_effect pushed
  rw [sp, r10, r11, mem] at effects
  exact effects


private theorem stack_accesses (slots : List (Reg × Nat)) (s : CPU) :
    dataTrace (slots.map wordsInstr) s =
      slots.map (fun slot => Access.write (s.reg 2 + BitVec.ofNat 64 slot.2) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.map_cons, dataTrace, wordsInstr, Op.accesses, List.cons_append, List.nil_append,
      ih, Instruction.step, Width.store, reg_write, reg_advance]

theorem save_accesses (s : CPU) :
    dataTrace savePrefix s =
      saveLocations.map (fun slot => Access.write (frame s + BitVec.ofNat 64 slot.2) .double) := by
  simp only [savePrefix, dataTrace, Op.accesses, List.nil_append, stack_accesses]
  have sp : ((⟨.addi 2 2 (-112), 2⟩ : Instruction).step s).reg 2 = frame s := by
    simp [Instruction.step, reg_put, frame]
  rw [sp]

set_option linter.unusedSimpArgs false in
theorem setup_accesses (s : CPU) : dataTrace setupOps s = [.read (s.reg 10 + 8) .double] := by
  simp (config := {decide := true}) [setupOps, dataTrace, Op.accesses, Instruction.step,
    reg_put, reg_advance, reg_zero, List.nil_append, List.cons_append, BitVec.add_assoc,
    show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add]
  exact reg_zero s

theorem prologue_accesses (s : CPU) :
    dataTrace (prologueBlock.filterMap projectedInstruction) s =
      (saveLocations.map (fun slot => Access.write (frame s + BitVec.ofNat 64 slot.2) .double)) ++
        [.read (s.reg 10 + 8) .double] := by
  rw [prologue_instructions, prologue_parts, dataTrace_append, save_accesses, setup_accesses, save_effect]
  change _ ++ [Access.read ((s.put 2 (frame s)).reg 10 + 8) .double] = _
  simp (config := {decide := true}) only [reg_put, if_false]

set_option linter.unusedSimpArgs false in
theorem endpoint_effect (s : CPU) :
    (run endpointOps s).reg 10 = s.reg 9 + 32 ∧
    (run endpointOps s).reg 11 = s.reg 26 + 32 ∧
    (run endpointOps s).reg 12 = 32 ∧
    (run endpointOps s).mem = s.mem := by
  simp (config := {decide := true}) only [endpointOps, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    BitVec.add_assoc, show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl]

set_option linter.unusedSimpArgs false in
theorem endpoint_accesses (s : CPU) :
    dataTrace (endpointBlock.filterMap projectedInstruction) s =
    [] := by
  rw [endpoint_instructions]
  simp (config := {decide := true}) only [endpointOps, dataTrace, Op.accesses, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    List.nil_append, List.cons_append, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem clock_effect (s : CPU) :
    (run clockOps s).reg 10 = s.reg 19 ∧
    (run clockOps s).reg 11 = s.reg 9 + 72 ∧
    (run clockOps s).reg 12 = 16 ∧
    (run clockOps s).mem = s.mem.write64 (s.reg 9 + 64) (s.mem.read64 (s.reg 26 + 24) + 1) := by
  simp (config := {decide := true}) only [clockOps, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    BitVec.add_assoc, show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl]

set_option linter.unusedSimpArgs false in
theorem clock_accesses (s : CPU) :
    dataTrace (clockBlock.filterMap projectedInstruction) s =
    [.read (s.reg 26 + 24) .double, .write (s.reg 9 + 64) .double] := by
  rw [clock_instructions]
  simp (config := {decide := true}) only [clockOps, dataTrace, Op.accesses, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    List.nil_append, List.cons_append, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem protocolDestination_effect (s : CPU) :
    (run protocolDestinationOps s).reg 10 = s.reg 9 + 88 ∧
    (run protocolDestinationOps s).mem = s.mem := by
  simp (config := {decide := true}) only [protocolDestinationOps, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    BitVec.add_assoc, show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl]

set_option linter.unusedSimpArgs false in
theorem protocolDestination_accesses (s : CPU) :
    dataTrace (protocolDestinationBlock.filterMap projectedInstruction) s =
    [] := by
  rw [protocolDestination_instructions]
  simp (config := {decide := true}) only [protocolDestinationOps, dataTrace, Op.accesses, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    List.nil_append, List.cons_append, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem protocolSource_effect (s : CPU) :
    (run protocolSourceOps s).reg 11 = s.reg 11 + (-872 : Addr) ∧
    (run protocolSourceOps s).reg 12 = 6 ∧
    (run protocolSourceOps s).mem = s.mem := by
  simp (config := {decide := true}) only [protocolSourceOps, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    BitVec.add_assoc, show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl]

set_option linter.unusedSimpArgs false in
theorem protocolSource_accesses (s : CPU) :
    dataTrace (protocolSourceBlock.filterMap projectedInstruction) s =
    [] := by
  rw [protocolSource_instructions]
  simp (config := {decide := true}) only [protocolSourceOps, dataTrace, Op.accesses, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    List.nil_append, List.cons_append, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem nonce_effect (s : CPU) :
    (run nonceOps s).reg 10 = s.reg 10 + 3 ∧
    (run nonceOps s).reg 11 = s.reg 20 + 16 ∧
    (run nonceOps s).reg 12 = 12 := by
  simp (config := {decide := true}) only [nonceOps, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    BitVec.add_assoc, show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl]

set_option linter.unusedSimpArgs false in
theorem nonce_accesses (s : CPU) :
    dataTrace (nonceBlock.filterMap projectedInstruction) s =
    [.write (s.reg 10 + 0) .byte, .write (s.reg 10 + 1) .byte, .write (s.reg 10 + 2) .byte] := by
  rw [nonce_instructions]
  simp (config := {decide := true}) only [nonceOps, dataTrace, Op.accesses, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    List.nil_append, List.cons_append, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem idNonce_effect (s : CPU) :
    (run idNonceOps s).reg 10 = s.reg 19 ∧
    (run idNonceOps s).reg 11 = s.reg 10 + 2 ∧
    (run idNonceOps s).reg 12 = 16 ∧
    (run idNonceOps s).reg 18 = s.reg 10 + 2 := by
  simp (config := {decide := true}) only [idNonceOps, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    BitVec.add_assoc, show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl]

set_option linter.unusedSimpArgs false in
theorem idNonce_accesses (s : CPU) :
    dataTrace (idNonceBlock.filterMap projectedInstruction) s =
    [.write (s.reg 10 + 0) .byte, .write (s.reg 10 + 1) .byte] := by
  rw [idNonce_instructions]
  simp (config := {decide := true}) only [idNonceOps, dataTrace, Op.accesses, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    List.nil_append, List.cons_append, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem find_effect (s : CPU) :
    (run findOps s).reg 10 = s.reg 26 ∧
    (run findOps s).reg 11 = s.reg 20 + 40 ∧
    (run findOps s).mem = s.mem := by
  simp (config := {decide := true}) only [findOps, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    BitVec.add_assoc, show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl]

set_option linter.unusedSimpArgs false in
theorem find_accesses (s : CPU) :
    dataTrace (findBlock.filterMap projectedInstruction) s =
    [] := by
  rw [find_instructions]
  simp (config := {decide := true}) only [findOps, dataTrace, Op.accesses, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    List.nil_append, List.cons_append, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem sequence_effect (s : CPU) :
    (run sequenceOps s).reg 10 = s.reg 18 + 16 ∧
    (run sequenceOps s).reg 11 = s.reg 10 ∧
    (run sequenceOps s).reg 12 = 8 ∧
    (run sequenceOps s).mem = s.mem := by
  simp (config := {decide := true}) only [sequenceOps, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    BitVec.add_assoc, show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl]

set_option linter.unusedSimpArgs false in
theorem sequence_accesses (s : CPU) :
    dataTrace (sequenceBlock.filterMap projectedInstruction) s =
    [] := by
  rw [sequence_instructions]
  simp (config := {decide := true}) only [sequenceOps, dataTrace, Op.accesses, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    List.nil_append, List.cons_append, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem restore_effect (s : CPU) :
    (run restoreOps s).reg 1 = s.mem.read64 (s.reg 2 + 0) ∧
    (run restoreOps s).reg 8 = s.mem.read64 (s.reg 2 + 8) ∧
    (run restoreOps s).reg 9 = s.mem.read64 (s.reg 2 + 16) ∧
    (run restoreOps s).reg 18 = s.mem.read64 (s.reg 2 + 24) ∧
    (run restoreOps s).reg 19 = s.mem.read64 (s.reg 2 + 32) ∧
    (run restoreOps s).reg 20 = s.mem.read64 (s.reg 2 + 40) ∧
    (run restoreOps s).reg 21 = s.mem.read64 (s.reg 2 + 48) ∧
    (run restoreOps s).reg 22 = s.mem.read64 (s.reg 2 + 56) ∧
    (run restoreOps s).reg 23 = s.mem.read64 (s.reg 2 + 64) ∧
    (run restoreOps s).reg 24 = s.mem.read64 (s.reg 2 + 72) ∧
    (run restoreOps s).reg 25 = s.mem.read64 (s.reg 2 + 80) ∧
    (run restoreOps s).reg 26 = s.mem.read64 (s.reg 2 + 88) ∧
    (run restoreOps s).reg 27 = s.mem.read64 (s.reg 2 + 96) ∧
    (run restoreOps s).reg 2 = s.reg 2 + 112 ∧
    (run restoreOps s).mem = s.mem := by
  simp (config := {decide := true}) only [restoreOps, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    BitVec.add_assoc, show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl]

set_option linter.unusedSimpArgs false in
theorem restore_accesses (s : CPU) :
    dataTrace (restoreBlock.filterMap projectedInstruction) s =
    [.read (s.reg 2 + 0) .double, .read (s.reg 2 + 8) .double, .read (s.reg 2 + 16) .double,
     .read (s.reg 2 + 24) .double, .read (s.reg 2 + 32) .double, .read (s.reg 2 + 40) .double,
     .read (s.reg 2 + 48) .double, .read (s.reg 2 + 56) .double, .read (s.reg 2 + 64) .double,
     .read (s.reg 2 + 72) .double, .read (s.reg 2 + 80) .double, .read (s.reg 2 + 88) .double,
     .read (s.reg 2 + 96) .double] := by
  rw [restore_instructions]
  simp (config := {decide := true}) only [restoreOps, dataTrace, Op.accesses, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_zero, reg_write,
    memory_put, memory_advance, Width.store, Width.load, BitVec.add_zero, show ∀ x : Addr, (0 : Addr) + x = x from BitVec.zero_add, if_false, if_true,
    List.nil_append, List.cons_append, BitVec.add_assoc]

end Discv5.ChallengeNew.RISCV64
