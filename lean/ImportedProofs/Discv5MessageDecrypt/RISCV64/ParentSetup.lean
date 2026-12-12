import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentLayout
namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 14000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

def parentSetup (linked : LinkedImage) (s : CPU) : CPU :=
  run ((prologue linked).filterMap projectedInstruction) s

def savedRegisters : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def saveMemory (s : CPU) : Memory :=
  Crypto.HMACSHA256.ARM64.writeWords s.mem (privateStack s) (fun i => s.reg savedRegisters[i]!) 13

def headerCountAddress (s : CPU) := s.reg 10 + 544#64
def packetCountAddress (s : CPU) := s.reg 12 + 16#64

def setupTrace (s : CPU) : List Access :=
  ((List.range 13).map fun i => Access.write (privateStack s + BitVec.ofNat 64 (8 * i)) .double) ++
    [.read (headerCountAddress s) .double, .read (packetCountAddress s) .double]

def setupInstructions : List Instruction :=
  [⟨.addi 2 2 (-1424#64), 4⟩,
   ⟨.store .double 1 2 0, 2⟩,
   ⟨.store .double 8 2 8, 2⟩,
   ⟨.store .double 9 2 16, 2⟩,
   ⟨.store .double 18 2 24, 2⟩,
   ⟨.store .double 19 2 32, 2⟩,
   ⟨.store .double 20 2 40, 2⟩,
   ⟨.store .double 21 2 48, 2⟩,
   ⟨.store .double 22 2 56, 2⟩,
   ⟨.store .double 23 2 64, 2⟩,
   ⟨.store .double 24 2 72, 2⟩,
   ⟨.store .double 25 2 80, 2⟩,
   ⟨.store .double 26 2 88, 2⟩,
   ⟨.store .double 27 2 96, 2⟩,
   ⟨.add 9 0 10, 2⟩,
   ⟨.add 18 0 11, 2⟩,
   ⟨.add 19 0 12, 2⟩,
   ⟨.add 20 0 13, 2⟩,
   ⟨.load .double 21 9 544, 4⟩,
   ⟨.load .double 22 19 16, 4⟩]

theorem setup_instructions (linked : LinkedImage) :
    (prologue linked).filterMap projectedInstruction = setupInstructions := by
  cases linked <;> decide +kernel

private def enter (s : CPU) : CPU :=
  (s.advance 4).put 2 (privateStack s)

private def saved (s : CPU) (n : Nat) : CPU :=
  ((enter s).advance (2*n)).write
    (Crypto.HMACSHA256.ARM64.writeWords s.mem (privateStack s) (fun i => s.reg savedRegisters[i]!) n)

private theorem save_step (s : CPU) (n : Nat) (other : savedRegisters[n]! ≠ (2 : Reg)) :
    (⟨.store .double savedRegisters[n]! 2 (BitVec.ofNat 64 (8*n)), 2⟩ : Instruction).step (saved s n) =
      saved s (n+1) := by
  simp only [Instruction.step, saved, enter, Width.store, Crypto.HMACSHA256.ARM64.writeWords,
    reg_write, reg_advance, reg_put, memory_advance, memory_put, memory_write]
  simp only [if_pos rfl, if_neg other, show (2 : Reg) ≠ 0 from by decide, Bool.false_eq_true]
  simp [CPU.advance, CPU.write, BitVec.ofNat_add, Nat.mul_add, BitVec.add_assoc]
  split
  next h => rw [h]; rfl
  next _ => rfl

private theorem save_prefix_image (n : Nat) (fit : n < 13) :
    setupInstructions.take (n+2) = setupInstructions.take (n+1) ++
      [⟨.store .double savedRegisters[n]! 2 (BitVec.ofNat 64 (8*n)), 2⟩] := by
  interval_cases n <;> decide +kernel

private theorem save_register_nonsp (n : Nat) (fit : n < 13) : savedRegisters[n]! ≠ (2 : Reg) := by
  interval_cases n <;> decide +kernel

private theorem save_prefix (s : CPU) (n : Nat) (fit : n ≤ 13) :
    run (setupInstructions.take (n+1)) s = saved s n := by
  induction n with
  | zero =>
    simp [setupInstructions, run, Instruction.step, saved, enter, privateStack, BitVec.sub_eq_add_neg,
      CPU.advance, CPU.write, memory_put, memory_advance, Crypto.HMACSHA256.ARM64.writeWords]
    cases s; rfl
  | succ n ih =>
    rw [save_prefix_image n (by omega)]
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show (setupInstructions.take (n+1)).foldl (fun st i => Instruction.step i st) s = saved s n from ih (by omega)]
    exact save_step s n (save_register_nonsp n (by omega))

private theorem after_saves (s : CPU) :
    parentSetup .runner s = run (setupInstructions.drop 14) (saved s 13) := by
  unfold parentSetup
  rw [setup_instructions, ← save_prefix s 13 (by omega)]
  unfold run
  rw [← List.foldl_append, List.take_append_drop]


theorem parent_setup_shape (linked : LinkedImage) (s : CPU) :
    (parentSetup linked s).pc = s.pc + 46#64 ∧
    (parentSetup linked s).reg 2 = privateStack s ∧
    (parentSetup linked s).reg 9 = s.reg 10 ∧
    (parentSetup linked s).reg 18 = s.reg 11 ∧
    (parentSetup linked s).reg 19 = s.reg 12 ∧
    (parentSetup linked s).reg 20 = s.reg 13 ∧
    (parentSetup linked s).reg 21 = (saveMemory s).read64 (headerCountAddress s) ∧
    (parentSetup linked s).reg 22 = (saveMemory s).read64 (packetCountAddress s) ∧
    (parentSetup linked s).mem = saveMemory s := by
  have h : parentSetup linked s = parentSetup .runner s := by
    unfold parentSetup
    rw [setup_instructions, setup_instructions]
  rw [h, after_saves]
  have tail : setupInstructions.drop 14 =
      [⟨.add 9 0 10, 2⟩, ⟨.add 18 0 11, 2⟩, ⟨.add 19 0 12, 2⟩, ⟨.add 20 0 13, 2⟩,
       ⟨.load .double 21 9 544, 4⟩, ⟨.load .double 22 19 16, 4⟩] := rfl
  rw [tail]
  simp only [run, List.foldl_cons, List.foldl_nil, Instruction.step, pc_put, pc_advance,
    memory_put, memory_advance, reg_put, reg_advance, Width.load, saved, enter, pc_write,
    reg_write, memory_write, saveMemory, headerCountAddress, packetCountAddress]
  simp [BitVec.add_assoc, reg_zero]


private theorem saves_observed (s : CPU) (n : Nat) (fit : n ≤ 13) :
    Discv5.Reseed.RISCV64.dataTrace (setupInstructions.take (n+1)) s =
      (List.range n).map (fun i => Access.write (privateStack s + BitVec.ofNat 64 (8 * i)) .double) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [save_prefix_image n (by omega), Discv5.Reseed.RISCV64.dataTrace_append,
      save_prefix s n (by omega), ih (by omega), List.range_succ, List.map_append]
    simp [Discv5.Reseed.RISCV64.dataTrace, Op.accesses, saved, enter, reg_write, reg_advance, reg_put]

theorem setup_observations (linked : LinkedImage) (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace ((prologue linked).filterMap projectedInstruction) s = setupTrace s := by
  rw [setup_instructions, ← List.take_append_drop 14 setupInstructions,
    Discv5.Reseed.RISCV64.dataTrace_append, saves_observed s 13 (by decide),
    save_prefix s 13 (by decide)]
  have tail : setupInstructions.drop 14 =
      [⟨.add 9 0 10, 2⟩, ⟨.add 18 0 11, 2⟩, ⟨.add 19 0 12, 2⟩, ⟨.add 20 0 13, 2⟩,
       ⟨.load .double 21 9 544, 4⟩, ⟨.load .double 22 19 16, 4⟩] := rfl
  rw [tail]
  simp only [Discv5.Reseed.RISCV64.dataTrace, Op.accesses, Instruction.step,
    reg_write, memory_put, memory_advance, reg_put, reg_advance, Width.load, saved, enter,
    setupTrace, headerCountAddress, packetCountAddress]
  simp [reg_zero]

#print axioms parent_setup_shape
#print axioms setup_observations


theorem setup_keeps_register (linked : LinkedImage) (s : CPU) (r : Reg)
    (p2 : r ≠ 2) (p9 : r ≠ 9) (p18 : r ≠ 18) (p19 : r ≠ 19)
    (p20 : r ≠ 20) (p21 : r ≠ 21) (p22 : r ≠ 22) :
    (parentSetup linked s).reg r = s.reg r := by
  have exact : parentSetup linked s = parentSetup .runner s := by
    unfold parentSetup
    rw [setup_instructions, setup_instructions]
  rw [exact, after_saves]
  have tail : setupInstructions.drop 14 =
      [⟨.add 9 0 10, 2⟩, ⟨.add 18 0 11, 2⟩, ⟨.add 19 0 12, 2⟩, ⟨.add 20 0 13, 2⟩,
       ⟨.load .double 21 9 544, 4⟩, ⟨.load .double 22 19 16, 4⟩] := rfl
  rw [tail]
  by_cases zero : r = 0
  · subst r; rfl
  · simp only [run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_put, reg_advance,
      if_neg zero, if_neg p9, if_neg p18, if_neg p19, if_neg p20, if_neg p21, if_neg p22,
      reg_write, saved, enter, if_neg p2]
end Discv5.MessageDecrypt.RISCV64
