import ImportedProofs.Discv5ENRDecode.RISCV64.EarlyExit

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)

variable {linked : LinkedImage} {s t : CPU}

def tablePtr (s : CPU) := s.reg 18 + 480#64
def inputOffset (s : CPU) := s.mem.read64 (s.reg 9 + 8#64)
def withTable (s : CPU) := s.mem.write64 (tablePtr s) 9624#64

theorem table_setup (h : Resident linked s) (pc : s.pc = linkedAddress linked + 76#64)
    (read : (Access.read (s.reg 9 + 8#64) .double).permitted s.mem = true)
    (write : (Access.write (tablePtr s) .double).permitted s.mem = true) :
    Executed linked s .at76 (Block.at76.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, scalar_step,
    Instruction.step, Op.accesses, pc, reg_put, BitVec.add_assoc]
  exact ⟨read, write⟩

theorem table_shape (linked : LinkedImage) (s : CPU) :
    let a := Block.at76.out linked s
    a.pc = s.pc + 22#64 ∧ a.reg 10 = s.reg 9 ∧ a.reg 11 = tablePtr s ∧
    a.reg 20 = inputOffset s + s.reg 9 ∧ a.reg 2 = s.reg 2 ∧ a.reg 9 = s.reg 9 ∧
    a.reg 18 = s.reg 18 ∧ a.reg 19 = s.reg 19 ∧ a.mem = withTable s := by
  simp (config := {decide := true}) [Block.out, Block.code, runCode, scalar_step, Instruction.step,
    reg_put, reg_write, Width.store, Width.load, withTable, tablePtr, inputOffset, BitVec.add_assoc]

theorem table_trace (linked : LinkedImage) (pc : s.pc = t.pc)
    (input : s.reg 9 = t.reg 9) (scratch : s.reg 18 = t.reg 18) :
    Block.at76.trace linked s = Block.at76.trace linked t := by
  simp (config := {decide := true}) [Block.trace, Block.code, codeEvents, scalar_step, Instruction.step,
    scalar_data, Op.accesses, reg_put, pc]
  exact ⟨input, scratch⟩

def parserStart (linked : LinkedImage) (s : CPU) := callState linked 98 (Block.at76.out linked s)

def parserEvents (linked : LinkedImage) (s : CPU) :=
  Block.at76.trace linked s ++ fetchGranules (callPC linked 98) 4

structure AtParser (linked : LinkedImage) (s a : CPU) : Prop where
  path : LocalRun linked s 8 (parserEvents linked s) a
  image : Resident linked a
  pc : a.pc = parserAddress linked
  link : a.reg 1 = linkedAddress linked + 102#64
  sp : a.reg 2 = s.reg 2
  input : a.reg 10 = s.reg 9
  table : a.reg 11 = tablePtr s
  payload : a.reg 20 = inputOffset s + s.reg 9
  record : a.reg 9 = s.reg 9
  scratch : a.reg 18 = s.reg 18
  output : a.reg 19 = s.reg 19
  memory : a.mem = withTable s

theorem reach_parser (h : Resident linked s) (pc : s.pc = linkedAddress linked + 76#64)
    (read : (Access.read (s.reg 9 + 8#64) .double).permitted s.mem = true)
    (write : (Access.write (tablePtr s) .double).permitted s.mem = true) :
    AtParser linked s (parserStart linked s) := by
  have ready := table_setup h pc read write
  obtain ⟨next, arg, rows, data, sp, input, scratch, output, mem⟩ := table_shape linked s
  have site : (Block.at76.out linked s).pc = callPC linked 98 := by
    rw [next, pc, BitVec.add_assoc]
    rfl
  obtain ⟨path, image⟩ := call_run ready.loaded (by decide : 98 ∈ externalCallSites) site
  obtain ⟨target, ra, other, stable⟩ := call_state linked 98 (Block.at76.out linked s)
  exact ⟨ready.run.thenRun path, image, target, ra.trans (by
    unfold resumePC callPC; rw [BitVec.add_assoc]; rfl),
    (other 2 (by decide)).trans sp, (other 10 (by decide)).trans arg, (other 11 (by decide)).trans rows,
    (other 20 (by decide)).trans data, (other 9 (by decide)).trans input,
    (other 18 (by decide)).trans scratch, (other 19 (by decide)).trans output, stable.trans mem⟩

end Discv5.ENRDecode.RISCV64
