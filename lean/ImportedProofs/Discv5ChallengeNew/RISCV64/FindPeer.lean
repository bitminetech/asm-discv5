import ImportedProofs.Discv5ChallengeNew.RISCV64.FindPrefix
import Proofs.Discv5NodeAddRISCV64PeerRegister

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D LeanRV64D.Functions Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (put run_read run_next_pc run_tick read_put read_put_other)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SetEndpoint.RISCV64 (put_patch)
open Discv5.NodeAdd.RISCV64 (successful_scalar_retirement immediate_patch register_binary_patch lui_patch)

theorem find_retirement_commutes {m out : RegisterMachine} {pc : Addr} {width : Nat}
    {operation : SailM ExecutionResult} (atPC : m.regs.get? .PC = some pc)
    (retirement : (Discv5.NodeAdd.RISCV64.retireScalar width operation).run m = .ok true out)
    (peer : Addr) (byte : BitVec 8)
    (commutes : ∀ after,
      operation.run (put m .nextPC (pc + BitVec.ofNat 64 width)) = .ok (.Retire_Success ()) after →
      operation.run (patchRAM (put m .nextPC (pc + BitVec.ofNat 64 width)) peer byte) =
        .ok (.Retire_Success ()) (patchRAM after peer byte)) :
    (Discv5.NodeAdd.RISCV64.retireScalar width operation).run (patchRAM m peer byte) =
      .ok true (patchRAM out peer byte) := by
  obtain ⟨exec, next, performed, nextPC, rfl⟩ := successful_scalar_retirement atPC retirement
  have pcPatched : (patchRAM m peer byte).regs.get? .PC = some pc := atPC
  have readPC : (get_arch_pc ()).run (patchRAM m peer byte) = .ok pc (patchRAM m peer byte) := run_read (patchRAM m peer byte) .PC pc pcPatched
  have nextPatched : (patchRAM exec peer byte).regs.get? .nextPC = some next := nextPC
  have operationPatched := commutes _ performed
  rw [← put_patch] at operationPatched
  simp only [Discv5.NodeAdd.RISCV64.retireScalar, run_bind, readPC, run_next_pc, operationPatched,
    run_tick _ _ nextPatched, run_pure]
  exact congrArg (EStateM.Result.ok true) (put_patch exec .PC next peer byte)

theorem find_register_retirement_commutes {m out : RegisterMachine} {pc : Addr} {width : Nat}
    {scalar : instruction}
    (kind : (∃ imm src dst op, scalar = .ITYPE (imm, src, dst, op)) ∨
      (∃ left right dst op, scalar = .RTYPE (right, left, dst, op)) ∨
      (∃ imm dst, scalar = .UTYPE (imm, dst, .LUI)))
    (atPC : m.regs.get? .PC = some pc)
    (retirement : (Discv5.NodeAdd.RISCV64.retireScalar width
      (Discv5.SetEndpoint.RISCV64.executeScalar scalar)).run m = .ok true out)
    (peer : Addr) (byte : BitVec 8) :
    (Discv5.NodeAdd.RISCV64.retireScalar width
      (Discv5.SetEndpoint.RISCV64.executeScalar scalar)).run (patchRAM m peer byte) =
        .ok true (patchRAM out peer byte) := by
  apply find_retirement_commutes atPC retirement peer byte
  intro after effect
  rcases kind with ⟨imm, src, dst, op, rfl⟩ | ⟨left, right, dst, op, rfl⟩ | ⟨imm, dst, rfl⟩
  · exact immediate_patch peer byte effect
  · exact register_binary_patch peer byte effect
  · exact lui_patch peer byte effect

open Discv5.Reseed.RISCV64 (UserDecodeProfile)
open Discv5.SetEndpoint.RISCV64 (branch_patch jal_patch jalr_patch)

theorem find_branch_retirement_commutes {m out : RegisterMachine} {pc : Addr} {width : Nat}
    {scalar : instruction}
    (kind : (∃ imm left right op, scalar = .BTYPE (imm, right, left, op) ∧
        Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1) ∨
      (∃ imm dst, scalar = .JAL (imm, dst) ∧ Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1) ∨
      (∃ imm src dst, scalar = .JALR (imm, src, dst)))
    (atPC : m.regs.get? .PC = some pc)
    (retirement : (Discv5.NodeAdd.RISCV64.retireScalar width
      (Discv5.SetEndpoint.RISCV64.executeScalar scalar)).run m = .ok true out)
    (peer : Addr) (byte : BitVec 8)
    (profile : UserDecodeProfile (put m .nextPC (pc + BitVec.ofNat 64 width)))
    (patched : UserDecodeProfile (patchRAM (put m .nextPC (pc + BitVec.ofNat 64 width)) peer byte)) :
    (Discv5.NodeAdd.RISCV64.retireScalar width
      (Discv5.SetEndpoint.RISCV64.executeScalar scalar)).run (patchRAM m peer byte) =
        .ok true (patchRAM out peer byte) := by
  apply find_retirement_commutes atPC retirement peer byte
  intro after effect
  let before := put m .nextPC (pc + BitVec.ofNat 64 width)
  have pcStable : before.regs.get? .PC = some pc := by
    exact (read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)).trans atPC
  have nextPC : before.regs.get? .nextPC = some (pc + BitVec.ofNat 64 width) := by
    exact read_put _ _ _
  have zca := run_currentlyEnabled_zca _ profile.misa
  have patchZca := run_currentlyEnabled_zca _ patched.misa
  have elp := profile.landing
  have patchElp := patched.landing
  rcases kind with ⟨imm, left, right, op, rfl, even⟩ | ⟨imm, dst, rfl, even⟩ | ⟨imm, src, dst, rfl⟩
  · exact branch_patch peer byte pcStable even zca patchZca effect
  · exact jal_patch peer byte pcStable nextPC even zca patchZca effect
  · exact jalr_patch peer byte nextPC zca elp patchZca patchElp effect

end Discv5.ChallengeNew.RISCV64
