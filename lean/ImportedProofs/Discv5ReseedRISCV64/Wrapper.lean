import ImportedProofs.Discv5ReseedRISCV64.WrapperAlgebra

namespace Discv5.Reseed.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

def localInstruction (site : Site) : Option Instruction :=
  (scalarOp site.instr).map (fun op => ⟨op, site.encoding.width⟩)

def saveOps : List Instruction := (prefixSites.take 14).filterMap localInstruction
def headerOps : List Instruction := ((prefixSites.drop 14).take 7).filterMap localInstruction
def keyOps : List Instruction := ((prefixSites.drop 21).take 8).filterMap localInstruction
def copyArgs : List Instruction := (prefixSites.drop 29).filterMap localInstruction
def shaArgs : List Instruction := resumeSites.filterMap localInstruction
def restoreOps : List Instruction := restoreSites.filterMap localInstruction

theorem local_sites : prefixSites.length = 31 ∧ saveOps.length = 14 ∧ headerOps.length = 7 ∧
    keyOps.length = 8 ∧ copyArgs.length = 2 ∧ shaArgs.length = 2 ∧ restoreOps.length = 15 := by
  decide +kernel

def savedRegisters : List Reg := [1,8,9,18,19,20,21,22,23,24,25,26,27]
def key (s : CPU) : Addr := s.reg 10 + 112#64
def payload (s : CPU) : Addr := frame s + 136#64
def copyOutput (s : CPU) : Addr := frame s + 168#64
def shaInput (s : CPU) : Addr := frame s + 112#64

def saveLocations : List (Reg × Nat) :=
  savedRegisters.zipIdx.map (fun (id,slot) => (id, slot * 8))

def savedMemory (s : CPU) : Memory :=
  saveLocations.foldl (wordFold (frame s) s.reg) s.mem

theorem run_cons (head : Instruction) (tail : List Instruction) (s : CPU) :
    run (head :: tail) s = run tail (head.step s) := rfl

theorem save_effect (s : CPU) :
    run saveOps s = { (s.put 2 (frame s)) with pc := s.pc + 28#64, mem := savedMemory s } := by
  let ids := savedRegisters.zipIdx.map (fun (id,slot) => (id,slot * 8))
  have instructions : saveOps = (⟨.addi 2 2 (-208), 2⟩ : Instruction) :: ids.map wordsInstr := by
    decide +kernel
  rw [instructions, run_cons, saveWordSequence]
  let shifted := (⟨.addi 2 2 (-208), 2⟩ : Instruction).step s
  have sp : shifted.reg 2 = frame s := by simp [shifted, Instruction.step, frame, BitVec.sub_eq_add_neg]
  change { shifted with
    pc := shifted.pc + BitVec.ofNat 64 (2 * ids.length)
    mem := ids.foldl (wordFold (shifted.reg 2) shifted.reg) shifted.mem } = _
  rw [sp]
  have regKnown : ∀ loc ∈ ids, shifted.reg loc.1 = s.reg loc.1 := by
    intro loc h
    have neq : loc.1 ≠ 2#5 := by
      simp only [ids, savedRegisters, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h
      repeat' rcases h with rfl | h
      all_goals decide +kernel
    simp only [shifted, Instruction.step, reg_put, reg_advance]
    split
    · rename_i zero
      rw [zero]
      exact (reg_zero s).symm
    · exact if_neg (show loc.1 ≠ (2 : Reg) from neq)
  have foldSame (xs : List (Reg × Nat)) (member : ∀ loc ∈ xs, loc ∈ ids) (mem : Memory) :
      xs.foldl (wordFold (frame s) shifted.reg) mem =
        xs.foldl (wordFold (frame s) s.reg) mem := by
    induction xs generalizing mem with
    | nil => rfl
    | cons loc xs ih =>
      simp only [List.foldl_cons, wordFold, regKnown _ (member _ List.mem_cons_self)]
      exact ih (fun q hq => member q (List.mem_cons_of_mem _ hq)) _
  rw [foldSame ids (fun _ h => h)]
  have pc : shifted.pc + BitVec.ofNat 64 (2 * ids.length) = s.pc + 28#64 := by
    have length : ids.length = 13 := by decide +kernel
    rw [length]
    change (s.pc + 2#64) + 26#64 = _
    rw [BitVec.add_assoc]
    rfl
  have regs : shifted.regs = (s.put 2 (frame s)).regs := by
    simp [shifted, Instruction.step, CPU.put, CPU.advance, frame, BitVec.sub_eq_add_neg]
  have mem : shifted.mem = s.mem := rfl
  rw [pc, mem]
  exact congrArg (fun r => (⟨s.pc+28#64,r,savedMemory s⟩ : CPU)) regs

def headerMemory (s : CPU) : Memory :=
  ((s.mem.write64 (s.reg 2 + 112#64) 88#64).write64 (s.reg 2 + 120#64) 24#64).write64
    (s.reg 2 + 128#64) 64#64

set_option linter.unusedSimpArgs false in
theorem header_effect (s : CPU) :
    run headerOps s = { (s.put 9 (s.reg 10)).put 5 64#64 with
      pc := s.pc + 18#64, mem := headerMemory s } := by
  rw [show headerOps = [⟨.add 9 0 10, 2⟩, ⟨.addi 5 0 88, 4⟩, ⟨.store .double 5 2 112, 2⟩,
      ⟨.addi 5 0 24, 2⟩, ⟨.store .double 5 2 120, 2⟩, ⟨.addi 5 0 64, 4⟩, ⟨.store .double 5 2 128, 2⟩]
    by decide +kernel]
  simp (config := {decide := true}) only [run, Instruction.step, Width.store, reg_put, reg_advance,
    reg_write, memory_advance, memory_write, memory_put, pc_put, pc_advance, pc_write, reg_zero, List.foldl_cons, List.foldl_nil,
    BitVec.zero_add, BitVec.add_assoc, headerMemory, if_true, if_false]
  simp [CPU.put, CPU.advance, CPU.write, BitVec.add_assoc, Vector.set_set]

def keyPiece (i : Nat) : List Instruction :=
  [⟨.load .double 5 9 (BitVec.ofNat 64 (112 + i)), 4⟩,
    ⟨.store .double 5 2 (BitVec.ofNat 64 (136 + i)), 2⟩]

theorem key_words : keyOps = [0,8,16,24].flatMap keyPiece := by decide +kernel

def copyWord (s : CPU) (i : Nat) : CPU :=
  let value := s.mem.read64 (s.reg 9 + BitVec.ofNat 64 (112 + i))
  { s.put 5 value with
    pc := s.pc + 6#64
    mem := s.mem.write64 (s.reg 2 + BitVec.ofNat 64 (136 + i)) value }

set_option linter.unusedSimpArgs false in
theorem key_piece (s : CPU) (i : Nat) : run (keyPiece i) s = copyWord s i := by
  simp (config := {decide := true}) only [keyPiece, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, Width.load, Width.store, reg_put, reg_advance, memory_advance, memory_put,
    BitVec.add_assoc, if_true, if_false, copyWord]
  simp [CPU.put, CPU.advance, CPU.write, BitVec.add_assoc]

theorem run_append (xs ys : List Instruction) (s : CPU) :
    run (xs ++ ys) s = run ys (run xs s) := by simp [run, List.foldl_append]

theorem key_pieces (offsets : List Nat) (s : CPU) :
    run (offsets.flatMap keyPiece) s = offsets.foldl copyWord s := by
  induction offsets generalizing s with
  | nil => rfl
  | cons off tail ih => simp only [List.flatMap_cons, List.foldl_cons, run_append, key_piece, ih]

theorem key_effect (s : CPU) : run keyOps s = [0,8,16,24].foldl copyWord s := by
  rw [key_words, key_pieces]

set_option linter.unusedSimpArgs false in
theorem copy_args (s : CPU) :
    run copyArgs s = { (s.put 10 (s.reg 2 + 168)).put 12 32 with pc := s.pc + 6 } := by
  rw [show copyArgs = [⟨.addi 10 2 168, 2⟩, ⟨.addi 12 0 32, 4⟩] by decide +kernel]
  simp only [run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_put, reg_advance, reg_zero]
  simp [CPU.put, CPU.advance, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem sha_args (s : CPU) :
    run shaArgs s = { (s.put 10 (s.reg 2 + 112)).put 11 (s.reg 9 + 112) with pc := s.pc + 6 } := by
  rw [show shaArgs = [⟨.addi 10 2 112, 2⟩, ⟨.addi 11 9 112, 4⟩] by decide +kernel]
  simp (config := {decide := true}) only [run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_put, reg_advance]
  simp [CPU.put, CPU.advance, BitVec.add_assoc]

def restoreInstruction (location : Reg × Nat) : Instruction :=
  ⟨.load .double location.1 2 (BitVec.ofNat 64 location.2), 2⟩

def restoreRegister (sp : Addr) (memory : Memory) (s : CPU) (location : Reg × Nat) : CPU :=
  (s.put location.1 (memory.read64 (sp + BitVec.ofNat 64 location.2))).advance 2

theorem restore_words (s : CPU) (locations : List (Reg × Nat))
    (notStack : ∀ a ∈ locations, a.1 ≠ (2 : Reg)) :
    run (locations.map restoreInstruction) s =
      locations.foldl (restoreRegister (s.reg 2) s.mem) s := by
  induction locations generalizing s with
  | nil => rfl
  | cons location tail ih =>
    simp only [List.map_cons, run_cons, List.foldl_cons]
    have step : (restoreInstruction location).step s =
        restoreRegister (s.reg 2) s.mem s location := rfl
    rw [step, ih _ (fun a h => notStack a (List.mem_cons_of_mem _ h))]
    have stack : (restoreRegister (s.reg 2) s.mem s location).reg 2 = s.reg 2 := by
      simp only [restoreRegister, reg_advance, reg_put]
      exact if_neg (Ne.symm (notStack location List.mem_cons_self))
    have memory : (restoreRegister (s.reg 2) s.mem s location).mem = s.mem := rfl
    rw [stack, memory]

theorem restore_opcodes : restoreOps =
    saveLocations.map restoreInstruction ++ [⟨.addi 2 2 208, 2⟩, ⟨.ret, 2⟩] := by
  decide +kernel

theorem restore_words_then_return (s : CPU)
    (notStack : ∀ a ∈ saveLocations, a.1 ≠ (2 : Reg)) :
    run restoreOps s =
      (⟨.ret, 2⟩ : Instruction).step
        ((⟨.addi 2 2 208, 2⟩ : Instruction).step
          (saveLocations.foldl (restoreRegister (s.reg 2) s.mem) s)) := by
  rw [restore_opcodes, run_append, restore_words _ _ notStack]
  rfl

end Discv5.Reseed.RISCV64
