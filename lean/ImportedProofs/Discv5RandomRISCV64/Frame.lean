import ImportedProofs.Discv5RandomRISCV64.Control
import ImportedProofs.Discv5ReseedRISCV64.ABI

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort LeanRV64D
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (frame saveLocations saveOps savedMemory restoreOps restore_abi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 7000000

def argumentOps : List Instruction :=
  [⟨.add 9 0 10,2⟩, ⟨.add 18 0 11,2⟩, ⟨.add 19 0 12,2⟩]

theorem entry_instructions (linked : LinkedImage) :
    (entryBlock linked).filterMap projectedInstruction = saveOps ++ argumentOps := by
  cases linked <;> decide +kernel

theorem restore_instructions (linked : LinkedImage) :
    (restoreBlock linked).filterMap projectedInstruction ++ [⟨.ret,2⟩] = restoreOps := by
  cases linked <;> decide +kernel

theorem entry_registers (linked : LinkedImage) (s : CPU) :
    let entered := run ((entryBlock linked).filterMap projectedInstruction) s
    entered.reg 2 = frame s ∧ entered.reg 9 = s.reg 10 ∧
      entered.reg 18 = s.reg 11 ∧ entered.reg 19 = s.reg 12 ∧ entered.mem = savedMemory s := by
  rw [entry_instructions,Discv5.Reseed.RISCV64.run_append,Discv5.Reseed.RISCV64.save_effect]
  simp (config := {decide := true}) [argumentOps,run,Instruction.step,reg_advance,reg_put,
    memory_put,memory_advance]
  change (s.put 2 (frame s)).reg 2 = frame s ∧
    (s.put 2 (frame s)).reg 0 + (s.put 2 (frame s)).reg 10 = s.reg 10 ∧
    (s.put 2 (frame s)).reg 11 = s.reg 11 ∧ (s.put 2 (frame s)).reg 12 = s.reg 12
  simp (config := {decide := true}) [reg_put]

theorem restore_registers (linked : LinkedImage) (before s : CPU)
    (stack : s.reg 2 = frame before) (returnEven : (before.reg 1).toNat % 2 = 0)
    (slots : ∀ u ∈ saveLocations, s.mem.read64 (frame before + BitVec.ofNat 64 u.2) = before.reg u.1) :
    let out := (⟨.ret,2⟩ : Instruction).step (run ((restoreBlock linked).filterMap projectedInstruction) s)
    out.pc = before.reg 1 ∧ out.reg 2 = before.reg 2 ∧
      (∀ u ∈ saveLocations, u.1 ≠ 0 → out.reg u.1 = before.reg u.1) ∧ out.mem = s.mem := by
  have effect := restore_abi before s stack returnEven slots
  rw [← restore_instructions linked,Discv5.Reseed.RISCV64.run_append] at effect
  exact effect

theorem entry_accesses (linked : LinkedImage) (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace ((entryBlock linked).filterMap projectedInstruction) s =
      saveLocations.map (fun slot => Access.write (frame s + BitVec.ofNat 64 slot.2) .double) := by
  rw [entry_instructions,Discv5.Reseed.RISCV64.dataTrace_append,Discv5.Reseed.RISCV64.save_trace]
  exact List.append_nil _

theorem restore_accesses (linked : LinkedImage) (s : CPU)
    (aligned : (s.reg 2).toNat % 16 = 0)
    (readable : ∀ a ∈ saveLocations, s.mem.canRead (s.reg 2 + BitVec.ofNat 64 a.2) 8 = true) :
    ∀ access ∈ Discv5.Reseed.RISCV64.dataTrace ((restoreBlock linked).filterMap projectedInstruction) s,
      access.permitted s.mem = true := by
  have equivalent : (restoreBlock linked).filterMap projectedInstruction =
      (Discv5.Reseed.RISCV64.restoreSites.take 14).filterMap Discv5.Reseed.RISCV64.projectedInstruction := by
    cases linked <;> decide +kernel
  rw [equivalent]
  exact Discv5.Reseed.RISCV64.restore_prefix_permissions aligned readable

def returnSite : Discv5.LogDistance.RISCV64.Site :=
  ⟨152, .compressed 0x8082, .C_JR (.Regidx 1), .JALR (0, .Regidx 1, .Regidx 0)⟩

theorem return_at {linked : LinkedImage} {base : Addr} {s : CPU}
    (position : s.pc = base + 152#64)
    (fit : base.toNat + 156 ≤ 2^64) (align : base.toNat % 4 = 0)
    (loaded : WrapperLoaded linked base s.mem) (executable : s.mem.canExec base 156 = true) :
    LogicalLocalPath linked base s [returnSite] ((⟨.ret,2⟩ : Instruction).step s) := by
  exact single_local (show returnSite ∈ sites linked by cases linked <;> simp [sites,returnSite])
    position rfl rfl (by simp [Op.accesses]) fit align loaded executable

end Discv5.Random.RISCV64
