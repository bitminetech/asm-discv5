import ImportedProofs.Discv5PacketDecode.RISCV64.LoadBELeaf

import ImportedProofs.Discv5ReseedRISCV64.ABI

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Site Encoding sites)

set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

private theorem site_cases (i : Fin 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega

def loadBESitePlan (which : Fin 10) : Site := Discv5.LoadBE.RISCV64.siteAt which

def loadBEOp : Fin 10 → Op
  | 0 => .addi 5 0 0
  | 1 => .branch .eq 11 0 18
  | 2 => .load .byte 6 10 0
  | 3 => .slli 5 5 8
  | 4 => .or 5 5 6
  | 5 => .addi 10 10 1
  | 6 => .addi 11 11 (-1)
  | 7 => .jump (-16)
  | 8 => .add 10 0 5
  | 9 => .ret
  | _ => .ret

theorem load_be_projection :
    ∀ i : Fin 10, scalarOp (loadBESitePlan i).instr = some (loadBEOp i) := by
  decide +kernel

def loadBEInstruction (i : Fin 10) : Instruction := ⟨loadBEOp i, (loadBESitePlan i).encoding.width⟩

def loadBEIteration : List (Fin 10) := [1,2,3,4,5,6,7]
def loadBEPlan : List (Fin 10) := [0] ++ (List.replicate 8 loadBEIteration).flatten ++ [1,8,9]

theorem load_be_plan_count : loadBEPlan.length = 60 := by decide +kernel

theorem load_be_valid (i : Fin 10) : validOperands (loadBEOp i) = true :=
  (show ∀ i : Fin 10, validOperands (loadBEOp i) = true by decide +kernel) i

private theorem site_geometry (i : Fin 10) :
    (loadBESitePlan i).offset = [0,2,4,8,10,14,16,18,20,22][i.val]! ∧
    (loadBESitePlan i).encoding.width = [2,2,4,2,4,2,2,2,2,2][i.val]! :=
  by rcases site_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

@[local simp] private theorem site_offset (i : Fin 10) :
    (loadBESitePlan i).offset = [0,2,4,8,10,14,16,18,20,22][i.val]! := (site_geometry i).1

@[local simp] private theorem site_width (i : Fin 10) :
    (loadBESitePlan i).encoding.width = [2,2,4,2,4,2,2,2,2,2][i.val]! := (site_geometry i).2

private theorem read_reg (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc := pc}).reg r = s.reg r := rfl

attribute [local simp] read_reg

@[local simp] private theorem read_after_put (s : CPU) (pc : Addr) (mem : Memory)
    (changed : Reg) (value : Addr) (r : Reg) :
    ({pc := pc, regs := (s.put changed value).regs, mem := mem} : CPU).reg r =
      (s.put changed value).reg r := rfl

def LeafLocalPath (base : Addr) : CPU → List (Fin 10) → Prop
  | _, [] => True
  | s, site :: tail =>
    let instruction := loadBEInstruction site
    s.pc = base + BitVec.ofNat 64 (loadBESitePlan site).offset ∧
    (∀ a ∈ instruction.op.accesses s, a.permitted s.mem = true) ∧
    LeafLocalPath base (instruction.step s) tail

def loadBERound (s : CPU) : CPU := run (loadBEIteration.map loadBEInstruction) s
def loadBEFinish (s : CPU) : CPU := run ([1,8,9].map loadBEInstruction) s

theorem load_be_round_shape {s : CPU} {base : Addr} {remaining : Nat}
    (pc : s.pc = base + 2#64)
    (count : s.reg 11#5 = BitVec.ofNat 64 (remaining + 1)) (small : remaining < 8)
    (read : s.mem.canRead (s.reg 10#5) 1 = true) :
    LeafLocalPath base s loadBEIteration ∧
    (loadBERound s).pc = base + 2#64 ∧
    (loadBERound s).reg 10#5 = s.reg 10#5 + 1#64 ∧
    (loadBERound s).reg 11#5 = BitVec.ofNat 64 remaining ∧
    (loadBERound s).reg 1#5 = s.reg 1#5 ∧ (loadBERound s).mem = s.mem := by
  have positive : BitVec.ofNat 64 (remaining + 1) ≠ 0#64 := by
    intro h
    have low := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remaining + 1 < 2^64)] at low
    have : (0#64).toNat = 0 := rfl
    omega
  have decremented : BitVec.ofNat 64 (remaining + 1) + 18446744073709551615#64 = BitVec.ofNat 64 remaining := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [show 1#64 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]
  have zero : s.reg 0#5 = 0#64 := rfl
  simp (config := {decide := true}) [LeafLocalPath, loadBERound, loadBEIteration, loadBEInstruction, loadBEOp,
    run, Instruction.step,
    Branch.taken, Op.accesses, Access.permitted, Width.bytes, Width.load, CPU.advance,
    pc_put, reg_put, zero, pc, count, positive, decremented, read, Nat.mod_one, BitVec.add_assoc]

theorem load_be_finish_shape {s : CPU} {base : Addr}
    (pc : s.pc = base + 2#64) (count : s.reg 11#5 = 0#64)
    (aligned : s.reg 1#5 &&& 1#64 = 0#64) :
    LeafLocalPath base s [1,8,9] ∧ (loadBEFinish s).pc = s.reg 1#5 ∧
    (loadBEFinish s).reg 10#5 = s.reg 5#5 ∧ (loadBEFinish s).mem = s.mem := by
  have zero : s.reg 0#5 = 0#64 := rfl
  simp (config := {decide := true}) [LeafLocalPath, loadBEFinish, loadBEInstruction, loadBEOp,
    run, Instruction.step,
    Branch.taken, Op.accesses, CPU.advance, pc_put, reg_put, zero, pc, count, BitVec.add_assoc]
  exact Discv5.Reseed.RISCV64.return_alignment _ (by
    have low := congrArg BitVec.toNat aligned
    simpa [BitVec.toNat_and, Nat.and_one_is_mod] using low)

def loadBERounds : Nat → List (Fin 10)
  | 0 => [1,8,9]
  | n + 1 => loadBEIteration ++ loadBERounds n

def loadBEEnding (s : CPU) (plan : List (Fin 10)) : CPU := run (plan.map loadBEInstruction) s

theorem LeafLocalPath.append {base : Addr} {s : CPU} {a b : List (Fin 10)}
    (first : LeafLocalPath base s a) (rest : LeafLocalPath base (loadBEEnding s a) b) :
    LeafLocalPath base s (a ++ b) := by
  induction a generalizing s with
  | nil => exact rest
  | cons step a ih =>
    exact ⟨first.1, first.2.1, ih first.2.2 rest⟩

theorem load_be_ending_append (s : CPU) (a b : List (Fin 10)) :
    loadBEEnding s (a ++ b) = loadBEEnding (loadBEEnding s a) b := by
  simp [loadBEEnding, run, List.map_append, List.foldl_append]

theorem load_be_rounds_shape {s : CPU} {base : Addr} {count : Nat}
    (pc : s.pc = base + 2#64) (remaining : s.reg 11#5 = BitVec.ofNat 64 count) (small : count ≤ 8)
    (reads : ∀ i < count, s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 i) 1 = true)
    (aligned : s.reg 1#5 &&& 1#64 = 0#64) :
    LeafLocalPath base s (loadBERounds count) ∧
    (loadBEEnding s (loadBERounds count)).pc = s.reg 1#5 ∧
    (loadBEEnding s (loadBERounds count)).mem = s.mem := by
  induction count generalizing s with
  | zero =>
    have done := load_be_finish_shape pc remaining aligned
    exact ⟨done.1, done.2.1, done.2.2.2⟩
  | succ count ih =>
    have read : s.mem.canRead (s.reg 10#5) 1 = true := by simpa using reads 0 (by omega)
    obtain ⟨ran, afterPC, afterPointer, nextCount, keptLink, keptMemory⟩ :=
      load_be_round_shape pc remaining (by omega) read
    have restReads : ∀ i < count, (loadBERound s).mem.canRead
        ((loadBERound s).reg 10#5 + BitVec.ofNat 64 i) 1 = true := by
      intro i inside
      rw [afterPointer, keptMemory, BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 by rfl,
        ← BitVec.ofNat_add]
      exact reads (1 + i) (by omega)
    have restLink : (loadBERound s).reg 1#5 &&& 1#64 = 0#64 :=
      (congrArg (fun x : Addr => x &&& 1#64) keptLink).trans aligned
    have rest := ih afterPC nextCount (by omega) restReads restLink
    change LeafLocalPath base s (loadBEIteration ++ loadBERounds count) ∧
      (loadBEEnding s (loadBEIteration ++ loadBERounds count)).pc = s.reg 1#5 ∧
      (loadBEEnding s (loadBEIteration ++ loadBERounds count)).mem = s.mem
    rw [load_be_ending_append, show loadBEEnding s loadBEIteration = loadBERound s from rfl]
    constructor
    · exact ran.append rest.1
    · constructor
      · exact Eq.trans rest.2.1 keptLink
      · exact Eq.trans rest.2.2 keptMemory

def loadBEFor (n : Nat) := [0] ++ loadBERounds n

theorem load_be_for_count (n : Nat) : (loadBEFor n).length = 7 * n + 4 := by
  have h : (loadBERounds n).length = 7 * n + 3 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [loadBERounds, List.length_append, ih, show loadBEIteration.length = 7 from rfl]
      omega
  rw [loadBEFor, List.length_append, h, List.length_singleton]
  omega

theorem load_be_plan_shape_for {n : Nat} {s : CPU} {base : Addr}
    (small : n ≤ 8) (pc : s.pc = base) (count : s.reg 11#5 = BitVec.ofNat 64 n)
    (reads : ∀ i < n, s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 i) 1 = true)
    (aligned : s.reg 1#5 &&& 1#64 = 0#64) :
    LeafLocalPath base s (loadBEFor n) ∧ (loadBEEnding s (loadBEFor n)).pc = s.reg 1#5 ∧
      (loadBEEnding s (loadBEFor n)).mem = s.mem := by
  let start := (loadBEInstruction 0).step s
  have first : LeafLocalPath base s [0] := ⟨by simpa using pc, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  have after : start.pc = base + 2#64 := by change s.pc + 2#64 = _; rw [pc]
  have value : start.reg 11#5 = BitVec.ofNat 64 n := by
    simpa (config := {decide := true}) [start, loadBEInstruction, loadBEOp, Instruction.step, reg_put, reg_advance] using count
  have pointer : start.reg 10#5 = s.reg 10#5 := by
    simp (config := {decide := true}) [start, loadBEInstruction, loadBEOp, Instruction.step, reg_put, reg_advance]
  have link : start.reg 1#5 = s.reg 1#5 := by
    simp (config := {decide := true}) [start, loadBEInstruction, loadBEOp, Instruction.step, reg_put, reg_advance]
  have rest := load_be_rounds_shape after value small (by simpa only [pointer] using reads) (by rwa [link])
  have plan : (loadBEFor n) = [0] ++ loadBERounds n := rfl
  rw [plan, load_be_ending_append]
  exact ⟨first.append rest.1, rest.2.1.trans link, rest.2.2⟩

theorem load_be_plan_shape {s : CPU} {base : Addr}
    (pc : s.pc = base) (count : s.reg 11#5 = 8#64)
    (reads : ∀ i < 8, s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 i) 1 = true)
    (aligned : s.reg 1#5 &&& 1#64 = 0#64) :
    LeafLocalPath base s loadBEPlan ∧ (loadBEEnding s loadBEPlan).pc = s.reg 1#5 ∧
      (loadBEEnding s loadBEPlan).mem = s.mem :=
  load_be_plan_shape_for (n := 8) (by decide) pc count reads aligned

private def loadWrites : Op → Option Reg
  | .addi r .. | .slli r .. | .or r .. | .add r .. | .load _ r .. => some r
  | _ => none

private theorem allowed_op_preserves (op : Op) (b : Nat) (s : CPU) (r : Reg)
    (known : loadWrites op ≠ some r)
    (allowed : op = .ret ∨ (∃ w x off, op = .load w x 10 off) ∨
      (∃ target x imm, op = .addi target x imm) ∨ (∃ target x imm, op = .slli target x imm) ∨
      (∃ target x y, op = .or target x y) ∨ (∃ target x y, op = .add target x y) ∨
      (∃ kind x y imm, op = .branch kind x y imm) ∨ (∃ imm, op = .jump imm)) :
    ((⟨op,b⟩ : Instruction).step s).reg r = s.reg r := by
  rcases allowed with rfl | ⟨w,x,off,rfl⟩ | ⟨t,x,imm,rfl⟩ | ⟨t,x,imm,rfl⟩ | ⟨t,x,y,rfl⟩ |
    ⟨t,x,y,rfl⟩ | ⟨kind,x,y,imm,rfl⟩ | ⟨imm,rfl⟩
  all_goals
    first
    | rfl
    | simp only [Instruction.step]; split <;> rfl
    | simp only [loadWrites] at known
      by_cases zero : r = 0
      · subst r
        exact reg_zero _
      · simp only [Instruction.step, reg_put, reg_advance, if_neg zero]
        rw [if_neg (fun same => known (congrArg some same.symm))]

theorem load_be_preserves (s : CPU) (plan : List (Fin 10)) (r : Reg)
    (h5 : r ≠ 5#5) (h6 : r ≠ 6#5) (h10 : r ≠ 10#5) (h11 : r ≠ 11#5) :
    (loadBEEnding s plan).reg r = s.reg r := by
  have single (i : Fin 10) (before : CPU) : ((loadBEInstruction i).step before).reg r = before.reg r := by
    apply allowed_op_preserves
    · rcases site_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [loadWrites, loadBEOp, h5, h6, h10, h11, Ne.symm]
    · rcases site_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [loadBEOp]
  induction plan generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change (loadBEEnding ((loadBEInstruction i).step s) rest).reg r = s.reg r
    exact (ih _).trans (single i s)

end Discv5.PacketDecode.RISCV64
