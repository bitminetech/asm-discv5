import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentSetup

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def restoredWord (s : CPU) (i : Nat) : Addr :=
  s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (8 * i))

def restoreInstructions : List Instruction :=
  [⟨.load .double 1 2 0, 2⟩, ⟨.load .double 8 2 8, 2⟩,
   ⟨.load .double 9 2 16, 2⟩, ⟨.load .double 18 2 24, 2⟩,
   ⟨.load .double 19 2 32, 2⟩, ⟨.load .double 20 2 40, 2⟩,
   ⟨.load .double 21 2 48, 2⟩, ⟨.load .double 22 2 56, 2⟩,
   ⟨.load .double 23 2 64, 2⟩, ⟨.load .double 24 2 72, 2⟩,
   ⟨.load .double 25 2 80, 2⟩, ⟨.load .double 26 2 88, 2⟩,
   ⟨.load .double 27 2 96, 2⟩, ⟨.addi 2#5 2#5 1424#64, 4⟩]

theorem restore_instructions (linked : LinkedImage) :
    (restore linked).filterMap projectedInstruction = restoreInstructions := by
  cases linked <;> decide +kernel

private theorem saved_register_nonsp (n : Nat) (fit : n < 13) :
    savedRegisters[n]! ≠ (2#5 : Reg) := by interval_cases n <;> decide +kernel

private theorem saved_register_nonzero (n : Nat) (fit : n < 13) :
    savedRegisters[n]! ≠ (0 : Reg) := by interval_cases n <;> decide +kernel

private theorem saved_register_distinct (i j : Nat) (ni : i < 13) (nj : j < 13) (apart : i ≠ j) :
    savedRegisters[i]! ≠ savedRegisters[j]! := by
  have nodup : savedRegisters.Nodup := by decide +kernel
  have ip : i < savedRegisters.length := ni
  have jp : j < savedRegisters.length := nj
  rw [getElem!_pos savedRegisters i ip, getElem!_pos savedRegisters j jp]
  exact fun h => apart (nodup.getElem_inj_iff.mp h)

private theorem restore_prefix_image (n : Nat) (fit : n < 13) :
    restoreInstructions.take (n+1) = restoreInstructions.take n ++
      [⟨.load .double savedRegisters[n]! 2 (BitVec.ofNat 64 (8 * n)), 2⟩] := by
  interval_cases n <;> decide +kernel

private theorem restore_prefix (s : CPU) (n : Nat) (fit : n ≤ 13) :
    let now := run (restoreInstructions.take n) s
    now.pc = s.pc + BitVec.ofNat 64 (2 * n) ∧
    now.mem = s.mem ∧ now.reg 2#5 = s.reg 2#5 ∧
    (∀ i < n, now.reg savedRegisters[i]! = restoredWord s i) ∧
    (∀ r, (∀ i < n, r ≠ savedRegisters[i]!) → now.reg r = s.reg r) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have hn : n < 13 := by omega
    dsimp only at ih ⊢
    rw [restore_prefix_image _ hn]
    let mid := run (restoreInstructions.take n) s
    have unfoldOne : run (restoreInstructions.take n ++
        [⟨.load .double savedRegisters[n]! 2 (BitVec.ofNat 64 (8 * n)), 2⟩]) s =
          (⟨.load .double savedRegisters[n]! 2 (BitVec.ofNat 64 (8 * n)), 2⟩ : Instruction).step mid := by
      simp [run, List.foldl_append, mid]
    rw [unfoldOne]
    obtain ⟨pc, mem, sp, loaded, kept⟩ := ih (by omega)
    have read : (⟨.load .double savedRegisters[n]! 2 (BitVec.ofNat 64 (8 * n)), 2⟩ : Instruction).step mid =
       (mid.advance 2).put savedRegisters[n]! (restoredWord s n) := by
      change (mid.advance 2).put savedRegisters[n]! (mid.mem.read64 (mid.reg 2#5 + BitVec.ofNat 64 (8 * n))) = _
      rw [show mid.mem = s.mem from mem, show mid.reg 2#5 = s.reg 2#5 from sp]
      rfl
    rw [read]
    refine ⟨?_, mem, ?_, ?_, ?_⟩
    · simp [show mid.pc = _ from pc, BitVec.ofNat_add, Nat.mul_add, BitVec.add_assoc]
    · have neq : (2#5 : Reg) ≠ savedRegisters[n]! := Ne.symm (saved_register_nonsp n hn)
      simpa only [reg_put, reg_advance, if_neg neq, if_neg (show (2#5 : Reg) ≠ 0 by decide)] using sp
    · intro i hi
      by_cases last : i = n
      · subst i
        simp only [reg_put, if_neg (saved_register_nonzero _ hn), if_true]
      · have neq := saved_register_distinct i n (by omega) hn last
        simpa only [reg_put, reg_advance, if_neg neq,
          if_neg (saved_register_nonzero i (by omega))] using loaded i (by omega)
    · intro r h
      by_cases zero : r = 0
      · subst r; rfl
      · simpa only [reg_put, reg_advance, if_neg zero, if_neg (h n (by omega))] using
          kept r (fun i hi => h i (by omega))

def restoredState (linked : LinkedImage) (s : CPU) : CPU :=
  run ((restore linked).filterMap projectedInstruction) s

private theorem restore_deallocate (mid s : CPU)
    (pc : mid.pc = s.pc + 26#64) (mem : mid.mem = s.mem) (sp : mid.reg 2#5 = s.reg 2#5)
    (loaded : ∀ i < 13, mid.reg savedRegisters[i]! = restoredWord s i)
    (kept : ∀ r, (∀ i < 13, r ≠ savedRegisters[i]!) → mid.reg r = s.reg r) :
    let out := (mid.advance 4).put 2#5 (mid.reg 2#5 + 1424#64)
    out.pc = s.pc + 30#64 ∧ out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 + 1424#64 ∧
    (∀ i < 13, out.reg savedRegisters[i]! = restoredWord s i) ∧
    (∀ r, r ≠ (2#5 : Reg) → (∀ i < 13, r ≠ savedRegisters[i]!) → out.reg r = s.reg r) := by
  refine ⟨?_, mem, ?_, ?_, ?_⟩
  · rw [pc_put, pc_advance, pc, BitVec.add_assoc]; rfl
  · simp only [reg_put, if_neg (show (2#5 : Reg) ≠ 0 by decide), if_true, reg_advance, sp]
  · intro i hi
    have other := saved_register_nonsp i hi
    simpa only [reg_put, reg_advance, if_neg other, if_neg (saved_register_nonzero i hi)] using loaded i hi
  · intro r other h
    by_cases zero : r = 0
    · subst r; rfl
    · simpa only [reg_put, reg_advance, if_neg other, if_neg zero] using kept r h

theorem restoration_fields (linked : LinkedImage) (s : CPU) :
    let out := restoredState linked s
    out.pc = s.pc + 30#64 ∧ out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 + 1424#64 ∧
    (∀ i < 13, out.reg savedRegisters[i]! = restoredWord s i) ∧
    (∀ r, r ≠ (2#5 : Reg) → (∀ i < 13, r ≠ savedRegisters[i]!) → out.reg r = s.reg r) := by
  dsimp only
  let mid := run (restoreInstructions.take 13) s
  have one : restoredState linked s = (mid.advance 4).put 2#5 (mid.reg 2#5 + 1424#64) := by
    unfold restoredState
    rw [restore_instructions]
    have list : restoreInstructions = restoreInstructions.take 13 ++ [⟨.addi 2#5 2#5 1424#64, 4⟩] := rfl
    refine (congrArg (fun instructions => run instructions s) list).trans ?_
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
  obtain ⟨pc, mem, sp, loaded, kept⟩ := restore_prefix s 13 (by decide)
  exact one.symm ▸ restore_deallocate mid s pc mem sp loaded kept

#print axioms restoration_fields


private theorem restore_prefix_trace (s : CPU) (n : Nat) (fit : n ≤ 13) :
    Discv5.Reseed.RISCV64.dataTrace (restoreInstructions.take n) s =
      (List.range n).map (fun i => Access.read (s.reg 2#5 + BitVec.ofNat 64 (8 * i)) .double) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have inside : n < 13 := by omega
    have sp := (restore_prefix s n (by omega)).2.2.1
    rw [restore_prefix_image n inside, Discv5.Reseed.RISCV64.dataTrace_append, ih (by omega),
      List.range_succ, List.map_append]
    congr 1
    change [Access.read ((run (restoreInstructions.take n) s).reg 2#5 + BitVec.ofNat 64 (8 * n)) .double] = _
    rw [sp]
    rfl

theorem restoration_trace (linked : LinkedImage) (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace ((restore linked).filterMap projectedInstruction) s =
      (List.range 13).map (fun i => Access.read (s.reg 2#5 + BitVec.ofNat 64 (8 * i)) .double) := by
  rw [restore_instructions]
  have split : restoreInstructions = restoreInstructions.take 13 ++ [⟨.addi 2#5 2#5 1424#64, 4⟩] := rfl
  refine (congrArg (fun xs => Discv5.Reseed.RISCV64.dataTrace xs s) split).trans ?_
  rw [Discv5.Reseed.RISCV64.dataTrace_append, restore_prefix_trace s 13 (by decide)]
  exact List.append_nil _

#print axioms restoration_trace
end Discv5.MessageDecrypt.RISCV64
