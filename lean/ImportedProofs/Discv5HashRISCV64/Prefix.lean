import ImportedProofs.Discv5HashRISCV64.Linear
namespace Discv5.Hash.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (dataTrace)
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000

def prefixOps (linked : LinkedImage) : List Instruction :=
  (prefixBlock linked).filterMap projectedInstruction
def wrapperFrame (s : CPU) : Addr := s.reg 2 - 448#64

def saveLocations : List (Reg × Nat) :=
  [(1,0),(8,8),(9,16),(18,24),(19,32),(20,40),(21,48),(22,56),(23,64),(24,72),(25,80),(26,88),(27,96)]

private def spills (slots : List (Reg × Nat)) : List Instruction :=
  slots.map fun (r,off) => ⟨.store .double r 2 (BitVec.ofNat 64 off),2⟩

def saveOps : List Instruction := ⟨.addi 2 2 (-448),2⟩ :: spills saveLocations

def argumentOps : List Instruction :=
  [⟨.add 9 0 12,2⟩, ⟨.add 18 0 13,2⟩, ⟨.addi 5 0 328,4⟩, ⟨.store .double 5 2 112,2⟩,
   ⟨.addi 5 0 24,2⟩, ⟨.store .double 5 2 120,2⟩, ⟨.store .double 11 2 128,2⟩,
   ⟨.add 12 0 11,2⟩, ⟨.add 11 0 10,2⟩, ⟨.addi 10 2 136,2⟩]

theorem prefix_ops (linked : LinkedImage) : prefixOps linked = saveOps ++ argumentOps := by cases linked <;> rfl

def prefixState (linked : LinkedImage) (s : CPU) : CPU := run (prefixOps linked) s

def prefixWrites (s : CPU) : List Access :=
  (saveLocations.map fun (_,off) => .write (wrapperFrame s + BitVec.ofNat 64 off) .double) ++
  [.write (wrapperFrame s + 112#64) .double, .write (wrapperFrame s + 120#64) .double,
   .write (wrapperFrame s + 128#64) .double]

private theorem spills_reg (slots : List (Reg × Nat)) (s : CPU) (r : Reg) :
    (run (spills slots) s).reg r = s.reg r := by
  induction slots generalizing s with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨r',off⟩
    rw [show spills ((r',off) :: rest) =
      (⟨.store .double r' 2 (BitVec.ofNat 64 off),2⟩ : Instruction) :: spills rest from rfl]
    rw [Discv5.Reseed.RISCV64.run_cons, ih]
    rfl

private theorem spills_trace (slots : List (Reg × Nat)) (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace (spills slots) s =
      slots.map (fun (_,off) => .write (s.reg 2 + BitVec.ofNat 64 off) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨r,off⟩
    simp only [spills, List.map_cons, Discv5.Reseed.RISCV64.dataTrace, Op.accesses, List.cons_append, List.nil_append]
    congr 1
    change Discv5.Reseed.RISCV64.dataTrace (spills rest)
      ((⟨.store .double r 2 (BitVec.ofNat 64 off),2⟩ : Instruction).step s) = _
    rw [ih]
    rfl

def shifted (s : CPU) : CPU := (⟨.addi 2 2 (-448),2⟩ : Instruction).step s

theorem shifted_sp (s : CPU) : (shifted s).reg 2 = wrapperFrame s := by
  simp [shifted, Instruction.step, reg_put, wrapperFrame, BitVec.sub_eq_add_neg]

theorem shifted_reg (s : CPU) (r : Reg) (outside : r ≠ 2) : (shifted s).reg r = s.reg r := by
  simp only [shifted, Instruction.step, reg_put, if_neg outside, reg_advance]
  by_cases zero : r = 0
  · simpa [zero] using (reg_zero s).symm
  · rw [if_neg zero]

theorem saved_regs (s : CPU) (r : Reg) :
    (run saveOps s).reg r = (shifted s).reg r := by
  rw [saveOps, Discv5.Reseed.RISCV64.run_cons, ← shifted]
  exact spills_reg saveLocations (shifted s) r

theorem reg_write (s : CPU) (mem : Memory) (r : Reg) : (s.write mem).reg r = s.reg r := rfl

set_option linter.unusedSimpArgs false in
theorem prefix_trace (linked : LinkedImage) (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace (prefixOps linked) s = prefixWrites s := by
  rw [prefix_ops, Discv5.Reseed.RISCV64.dataTrace_append]
  have saved : Discv5.Reseed.RISCV64.dataTrace saveOps s =
      saveLocations.map (fun (_,off) => .write (wrapperFrame s + BitVec.ofNat 64 off) .double) := by
    change Discv5.Reseed.RISCV64.dataTrace (spills saveLocations) (shifted s) = _
    rw [spills_trace, shifted_sp]
  rw [saved]
  let t := run saveOps s
  change _ ++ Discv5.Reseed.RISCV64.dataTrace argumentOps t = _
  have sp : t.reg 2 = wrapperFrame s := by
    unfold t
    rw [saved_regs, shifted_sp]
  simp (config := {decide := true}) only [argumentOps, prefixWrites, Discv5.Reseed.RISCV64.dataTrace,
    Instruction.step, Op.accesses, reg_put, reg_advance, reg_write, if_true, if_false,
    decide_true, List.nil_append, List.cons_append, sp]
  rfl

set_option linter.unusedSimpArgs false in
theorem prefix_regs (linked : LinkedImage) (s : CPU) :
    (prefixState linked s).reg 2 = wrapperFrame s ∧
    (prefixState linked s).reg 9 = s.reg 12 ∧ (prefixState linked s).reg 18 = s.reg 13 ∧
    (prefixState linked s).reg 10 = wrapperFrame s + 136#64 ∧
    (prefixState linked s).reg 11 = s.reg 10 ∧ (prefixState linked s).reg 12 = s.reg 11 := by
  rw [prefixState,prefix_ops,Discv5.Reseed.RISCV64.run_append]
  let t := run saveOps s
  change (run argumentOps t).reg 2 = wrapperFrame s ∧
    (run argumentOps t).reg 9 = s.reg 12 ∧ (run argumentOps t).reg 18 = s.reg 13 ∧
    (run argumentOps t).reg 10 = wrapperFrame s + 136#64 ∧
    (run argumentOps t).reg 11 = s.reg 10 ∧ (run argumentOps t).reg 12 = s.reg 11
  have sp : t.reg 2 = wrapperFrame s := by
    unfold t
    rw [saved_regs, shifted_sp]
  have held (r : Reg) (outside : r ≠ 2) : t.reg r = s.reg r :=
    (saved_regs s r).trans (shifted_reg s r outside)
  have r10 := held 10 (by decide)
  have r11 := held 11 (by decide)
  have r12 := held 12 (by decide)
  have r13 := held 13 (by decide)
  simp (config := {decide := true}) only [argumentOps, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, reg_put, reg_advance, reg_write, if_true, if_false, decide_true, reg_zero,
    BitVec.zero_add, BitVec.zero_add, BitVec.add_zero, sp, r10, r11, r12, r13, and_self]
  change True ∧ 0#64 + s.reg 12 = s.reg 12 ∧ 0#64 + s.reg 13 = s.reg 13 ∧
    wrapperFrame s + 136#64 = wrapperFrame s + 136#64 ∧ 0#64 + s.reg 10 = s.reg 10 ∧ 0#64 + s.reg 11 = s.reg 11
  simp

end Discv5.Hash.RISCV64
