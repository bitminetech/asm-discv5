import Proofs.Discv5ShellReceiveMacOSX86Fetch
import Proofs.Discv5ShellReceiveX86_64LinuxStack

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less pop_effect immediate_add return_effect continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popLength popState pop_facts pop_register_effect popRegister)

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem pop_slot_finite : ∀ n : Fin 6,
    instruction ⟨181+n.val, by have := n.isLt; omega⟩ = popInstruction n.val ∧
    offset ⟨181+n.val, by have := n.isLt; omega⟩ + popLength n.val =
      offset ⟨181+(n.val+1), by have := n.isLt; omega⟩ := by decide +kernel

theorem pop_slot (n : Nat) (fit : n < 6) :
    instruction ⟨181+n, by omega⟩ = popInstruction n ∧
    offset ⟨181+n, by omega⟩ + popLength n = offset ⟨181+(n+1), by omega⟩ :=
  pop_slot_finite ⟨n, fit⟩

theorem pop_properties (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨181, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n : Nat) (fit : n ≤ 6) :
    (popState u n).ms = none ∧ (popState u n).mem = u.mem ∧
      (popState u n).regs.rsp = spillAddress s (6-n) ∧
      (popState u n).rip = pcAt s.rip ⟨181+n, by change 181+n < 197; omega⟩ := by
  induction n with
  | zero => exact ⟨live, rfl, startSP, startPC⟩
  | succ n ih =>
    have old := ih (by omega)
    have prop := pop_facts (popState u n) n (by omega) old.1
    change (step (popInstruction n) (popState u n)).ms = none ∧
      (step (popInstruction n) (popState u n)).mem = u.mem ∧
      (step (popInstruction n) (popState u n)).regs.rsp = spillAddress s (6-(n+1)) ∧
      (step (popInstruction n) (popState u n)).rip = pcAt s.rip ⟨181+(n+1), by change 181+(n+1) < 197; omega⟩
    refine ⟨prop.1, prop.2.1.trans old.2.1, ?_, ?_⟩
    · rw [prop.2.2.1, old.2.2.1]
      rw [← show 6 - (n+1) + 1 = 6-n by omega, ← spill_one_less, BitVec.sub_add_cancel]
    · rw [prop.2.2.2, old.2.2.2]
      unfold pcAt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have next := (pop_slot n (by omega)).2
      exact congrArg (fun k : Nat => s.rip + BitVec.ofNat 64 k) next

end Discv5.ShellReceive.MacOS.X86_64
