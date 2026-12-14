import ImportedProofs.Discv5ENRDecode.RISCV64.LengthPath
import ImportedProofs.Discv5ENRDecode.Reference

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable {s t initial : CPU} {linked : LinkedImage}

def outcomeStatus : Outcome → Addr
  | .bufferTooSmall => 1
  | .invalidRecord => 4
  | .checked _ => 0

def invalidState (linked : LinkedImage) (s : CPU) := Block.at1004.out linked s
def invalidResult (linked : LinkedImage) (s : CPU) := returned linked (invalidState linked s)
def invalidEvents (linked : LinkedImage) (s : CPU) :=
  Block.at1004.trace linked s ++ returnEvents linked (invalidState linked s)

theorem invalid_shape (linked : LinkedImage) (s : CPU) :
    let t := invalidState linked s
    t.pc = s.pc + 2#64 ∧ t.reg 10 = 4 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  simp [invalidState, Block.out, Block.code, runCode, scalar_step, Instruction.step, reg_put]
  rfl

theorem invalid_return (h : Resident linked s) (pc : s.pc = linkedAddress linked + 1004#64)
    (frame : ExitFrame initial s) (even : (initial.reg 1).toNat % 2 = 0) :
    LocalRun linked s 16 (invalidEvents linked s) (invalidResult linked s) ∧
    ABIReturn initial (invalidState linked s) (invalidResult linked s) ∧
    (invalidResult linked s).reg 10 = 4 ∧ (invalidResult linked s).mem = s.mem := by
  have a : Executed linked s .at1004 (invalidState linked s) := by
    apply execute_block _ h
    simp [Enabled, Block.code, scalar_aligned, scalar_data, Op.accesses, pc]
  obtain ⟨next, status, stack, mem⟩ := invalid_shape linked s
  rw [pc, BitVec.add_assoc] at next
  have last := frame.keep stack mem
  have b := return_run a.loaded next last
  have result := return_shape linked last even
  exact ⟨a.run.thenRun b, result, result.status.trans status, result.memory.trans mem⟩

theorem invalid_trace (linked : LinkedImage) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    invalidEvents linked s = invalidEvents linked t := by
  obtain ⟨a, _, b, _⟩ := invalid_shape linked s
  obtain ⟨c, _, d, _⟩ := invalid_shape linked t
  unfold invalidEvents
  rw [return_trace linked (a.trans (by rw [pc, c])) (b.trans (sp.trans d.symm))]
  simp [Block.trace, Block.code, codeEvents, scalar_data, Op.accesses, pc]

theorem length_reference {size : Nat} {wire : ByteArray} (enough : 10240 ≤ size)
    (bad : ¬(0 < wire.size ∧ wire.size ≤ 300)) : reference size wire = .invalidRecord := by
  unfold reference referenceUsing
  rw [if_neg (Nat.not_lt.mpr enough)]
  by_cases empty : wire.size = 0
  · have eq : wire = ByteArray.empty := by
      apply ByteArray.ext
      apply Array.ext
      · exact empty
      · intro i hi _
        change i < wire.size at hi
        omega
    subst wire
    rfl
  have over : EthLib.Networking.Enr.MAX_RECORD_SIZE < wire.size :=
    show 300 < wire.size from by omega
  unfold EthLib.Networking.Enr.decode
  rw [if_pos over]
  rfl

theorem capacity_reference {size : Nat} (small : size < 10240) (wire : ByteArray) :
    reference size wire = .bufferTooSmall := by
  unfold reference referenceUsing
  rw [if_pos small]

end Discv5.ENRDecode.RISCV64
