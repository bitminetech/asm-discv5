import Proofs.Discv5NodeAddRISCV64ScalarResult

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SetEndpoint.RISCV64 (decodeGPR addi_form assignGPR_stack regNumber)

def stackMotion : instruction → Option (BitVec 64)
  | .ITYPE (imm,.Regidx 2,.Regidx 2,.ADDI) => some (imm.signExtend 64)
  | _ => none

def stackValue (current : Address) (op : instruction) : Address :=
  current + (stackMotion op).getD 0

theorem scalar_stack_motion {p : Placement} {initial s t : Machine} {base sp : Address}
    {op : instruction} (result : ScalarResult p initial s t base op)
    (changes : (∃ delta, op = .ITYPE (delta,.Regidx 2,.Regidx 2,.ADDI)) ∨
      (∀ dst, scalarDestination op = some dst → regNumber dst ≠ 2))
    (atSP : s.regs.get? .x2 = some sp)
    (effect : (executeScalar op).run s = .ok (.Retire_Success ()) t) :
    t.regs.get? .x2 = some (stackValue sp op) := by
  rcases changes with ⟨delta,rfl⟩ | unchanged
  · change (execute_ITYPE delta (.Regidx 2) (.Regidx 2) .ADDI).run s = _ at effect
    obtain ⟨value,known,rfl⟩ := addi_form effect
    have src : decodeGPR s (.Regidx 2) = some sp := atSP
    have equal := Option.some.inj (known.symm.trans src)
    rw [assignGPR_stack, if_pos (by decide), equal]
    rfl
  · have spEq := (result.stack unchanged).trans atSP
    have noMotion : stackMotion op = none := by
      unfold stackMotion
      split
      · exact (unchanged (.Regidx 2) rfl rfl).elim
      · rfl
    rw [stackValue,noMotion]
    change t.regs.get? .x2 = some (sp + 0#64)
    rw [BitVec.add_zero]
    exact spEq

end Discv5.NodeAdd.RISCV64
