import ImportedProofs.Discv5ENRDecode.RISCV64.Restore
import ImportedProofs.Discv5ReseedRISCV64.ABI

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 500000


variable {linked : LinkedImage} {s t initial : CPU}

def restored (linked : LinkedImage) (s : CPU) := Block.at1006.out linked s
def popped (linked : LinkedImage) (s : CPU) := Block.at1032.out linked (restored linked s)
def returned (linked : LinkedImage) (s : CPU) := Block.at1034.out linked (popped linked s)
def returnEvents (linked : LinkedImage) (s : CPU) :=
  (Block.at1006.trace linked s ++ Block.at1032.trace linked (restored linked s)) ++
    Block.at1034.trace linked (popped linked s)

structure ExitFrame (initial s : CPU) : Prop where
  stack : s.reg 2 = frameBase initial
  values : SlotsIntact initial s.mem
  reads : FrameAccess initial s.mem .read

structure ABIReturn (initial s out : CPU) : Prop where
  pc : out.pc = initial.reg 1
  stack : out.reg 2 = initial.reg 2
  status : out.reg 10 = s.reg 10
  restored : ∀ r ∈ saveRegisters, out.reg r = initial.reg r
  memory : out.mem = s.mem

theorem finish_shape (linked : LinkedImage) (u : CPU)
    (stack : u.reg 2 = frameBase initial) (result : u.reg 10 = s.reg 10)
    (kept : ∀ r ∈ saveRegisters, u.reg r = initial.reg r) (mem : u.mem = s.mem)
    (even : (initial.reg 1).toNat % 2 = 0) :
    ABIReturn initial s (Block.at1034.out linked (Block.at1032.out linked u)) := by
  let a := Block.at1032.out linked u
  let out := Block.at1034.out linked a
  have ret : out.pc = a.reg 1 &&& ~~~(1 : Addr) := rfl
  have regs (r : Reg) : out.reg r = a.reg r := rfl
  have other (r : Reg) (ne : r ≠ 2) : a.reg r = u.reg r := by
    simp [a, Block.out, Block.code, runCode, scalar_step, Instruction.step, reg_put]
    rw [if_neg (show r ≠ 2#5 from ne)]
    split
    next eq => rw [eq]; rfl
    next => rfl
  have mem' : out.mem = u.mem := rfl
  refine ⟨ret.trans ?_, (regs 2).trans ?_, (regs 10).trans ((other 10 (by decide)).trans result),
    ?_, mem'.trans mem⟩
  · rw [other 1 (by decide), kept 1 (by decide)]
    exact return_alignment _ even
  · simp (config := {decide := true}) [a, Block.out, Block.code, runCode, scalar_step,
      Instruction.step, reg_put]
    rw [show u.reg 2#5 = frameBase initial from stack, frameBase, BitVec.sub_add_cancel]
    rfl
  · intro r hr
    have ne : r ≠ 2 := by intro eq; subst r; exact (by decide : (2 : Reg) ∉ saveRegisters) hr
    exact (regs r).trans ((other r ne).trans (kept r hr))

theorem return_shape (linked : LinkedImage) (frame : ExitFrame initial s)
    (even : (initial.reg 1).toNat % 2 = 0) : ABIReturn initial s (returned linked s) := by
  obtain ⟨stack, result, kept, mem⟩ := restore_shape linked frame.stack frame.values
  exact finish_shape linked (Block.at1006.out linked s) stack result kept mem even

theorem popped_pc (linked : LinkedImage) (s : CPU) :
    (popped linked s).pc = s.pc + 28#64 := by
  have eq : (restored linked s).pc = s.pc + 26#64 := restore_pc _ _
  simp [popped, Block.out, Block.code, runCode, scalar_step, Instruction.step, eq, BitVec.add_assoc]

theorem return_run (h : Resident linked s) (pc : s.pc = linkedAddress linked + 1006#64)
    (frame : ExitFrame initial s) :
    LocalRun linked s 15 (returnEvents linked s) (returned linked s) := by
  have a := execute_block _ h (restore_ready pc frame.stack frame.reads)
  have b : Executed linked (restored linked s) .at1032 (popped linked s) := by
    apply execute_block _ a.loaded
    simp [Enabled, Block.code, scalar_aligned, scalar_data, Op.accesses, restore_pc, pc,
      BitVec.add_assoc]
  have c : Executed linked (popped linked s) .at1034 (returned linked s) := by
    apply execute_block _ b.loaded
    simp [Enabled, Block.code, scalar_aligned, scalar_data, Op.accesses, popped_pc, pc, BitVec.add_assoc]
  exact (a.run.thenRun b.run).thenRun c.run

theorem return_trace (linked : LinkedImage) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    returnEvents linked s = returnEvents linked t := by
  unfold returnEvents
  rw [restore_trace linked pc sp]
  have eq : (restored linked s).pc = (restored linked t).pc := by simp [restored, restore_pc, pc]
  simp [Block.trace, Block.code, codeEvents, scalar_data, Op.accesses, eq, popped_pc, pc]

end Discv5.ENRDecode.RISCV64
