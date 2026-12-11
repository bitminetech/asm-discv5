import ImportedProofs.Discv5RandomRISCV64.Control
import ImportedProofs.Discv5RandomReference

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)

set_option maxRecDepth 1000000
set_option maxHeartbeats 7000000

def remaining (s : CPU) : Nat := (s.reg 19#5).toNat
def portion (s : CPU) : Nat := min (remaining s) 32

theorem reduced_portion (s : CPU) :
    (reduced (clamped s)).reg 12#5 = BitVec.ofNat 64 (portion s) := by
  exact (reduced_fields _).2.2.2.1.trans (clamped_fields _).2.1

theorem remaining_reduced (s : CPU) :
    remaining (reduced (clamped s)) = remaining s - portion s := by
  change ((reduced (clamped s)).reg 19#5).toNat = _
  have r : (reduced (clamped s)).reg 19#5 = (clamped s).reg 19#5 - (clamped s).reg 12#5 :=
    (reduced_fields _).2.1
  rw [r,(clamped_fields s).2.2.1,(clamped_fields s).2.1]
  have inside : portion s ≤ remaining s := Nat.min_le_left _ _
  have short : portion s < 2^64 := by unfold portion; omega
  have portionNat : (BitVec.ofNat 64 (portion s)).toNat = portion s := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt short]
  rw [BitVec.toNat_sub_of_le]
  · exact congrArg (remaining s - ·) portionNat
  · change (BitVec.ofNat 64 (portion s)).toNat ≤ remaining s
    rwa [portionNat]

theorem remaining_decreases (s : CPU) (positive : 0 < remaining s) :
    remaining (reduced (clamped s)) < remaining s := by
  rw [remaining_reduced]
  exact Reference.chunk_decreases _ positive

def copyArgumentOps : List Instruction := [⟨.add 10 0 18,2⟩,⟨.addi 11 2 176,2⟩]

def copyPrepared (linked : LinkedImage) (s : CPU) : CPU :=
  run ((copyArgumentsBlock linked).filterMap projectedInstruction) s

theorem copyArgumentInstructions (linked : LinkedImage) :
    (copyArgumentsBlock linked).filterMap projectedInstruction = copyArgumentOps := by
  cases linked <;> decide +kernel

set_option linter.unusedSimpArgs false in
theorem copyArgumentRegisters (linked : LinkedImage) (s : CPU) :
    (copyPrepared linked s).reg 10 = s.reg 18 ∧ (copyPrepared linked s).reg 11 = s.reg 2 + 176#64 ∧
      (copyPrepared linked s).reg 12 = s.reg 12 ∧ (copyPrepared linked s).mem = s.mem := by
  unfold copyPrepared
  rw [copyArgumentInstructions]
  simp (config := {decide := true}) [copyArgumentOps,run,Instruction.step,reg_put,reg_advance,
    memory_put,memory_advance]
  rfl

theorem nativeCopyArgs {linked : LinkedImage} {base : Addr} {s : CPU}
    (fit : base.toNat + 156 ≤ 2^64) (alignment : base.toNat % 4 = 0)
    (pc : s.pc = base + 112#64) (loaded : WrapperLoaded linked base s.mem)
    (executable : s.mem.canExec base 156 = true) :
    LogicalLocalPath linked base s (copyArgumentsBlock linked) (copyPrepared linked s) ∧
      (copyPrepared linked s).pc = base + 116#64 := by
  have linear := (linear_spans linked).2.2.1
  have permitted : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace
      ((copyArgumentsBlock linked).filterMap projectedInstruction) s, a.permitted s.mem = true := by
    rw [copyArgumentInstructions]
    exact fun _ none => False.elim (List.not_mem_nil none)
  exact (LinearMemory.of_trace linear loaded executable permitted).replay linear
    (fun site h => List.mem_of_mem_drop (List.mem_of_mem_take h)) fit alignment pc

end Discv5.Random.RISCV64
