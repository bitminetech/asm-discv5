import ImportedProofs.Discv5ChallengeNew.RISCV64.FindStep
import ImportedProofs.Discv5ChallengeNew.RISCV64.FindAddresses

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (Populated put_populated)
open Discv5.SetEndpoint.RISCV64 (decodeGPR assignGPR regNumber numberedReg
  assignGPR_run read_gpr_known load_byte_result load_word_result store_word_result)

set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

open Discv5.Reseed.RISCV64 (UserDecodeProfile)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SetEndpoint.RISCV64 (decodeGPR_put_pc)
open Discv5.NodeAdd.RISCV64 (retireScalar successful_scalar_retirement)

variable {p : Placement} {initial s t : Machine} {width : Nat} {base pc peer : Address} {op : instruction}

theorem find_profile (entry : Discv5.NodeFind.RISCV64.Entry p initial base)
    (profile : UserDecodeProfile initial) (stable : Stable p initial s) : UserDecodeProfile s :=
  ⟨(stable.1.registers .misa rfl).trans profile.misa,
    (stable.1.registers .cur_privilege rfl).trans profile.user,
    (entry.platform.profile s stable).2⟩

abbrev findRetire (width : Nat) (op : instruction) :=
  retireScalar width (Discv5.SetEndpoint.RISCV64.executeScalar op)

theorem FindState.retired (entry : Discv5.NodeFind.RISCV64.Entry p initial base)
    (state : FindState p initial s) (atPC : s.regs.get? .PC = some pc)
    (grant : FindGrantAt p initial s pc op) (allowed : findDestination op = true)
    (supported : FindScalar op) (step : (findRetire width op).run s = .ok true t) :
    FindState p initial t := by
  obtain ⟨_, _, effect, _, rfl⟩ := successful_scalar_retirement atPC step
  exact state.scalarStep entry atPC grant allowed supported effect

theorem FindState.commutes (entry : Discv5.NodeFind.RISCV64.Entry p initial base)
    (profile : UserDecodeProfile initial) (state : FindState p initial s)
    (atPC : s.regs.get? .PC = some pc) (grant : FindGrantAt p initial s pc op)
    (supported : FindScalar op) (step : (findRetire width op).run s = .ok true t)
    (ram : p.ordinary peer) (away : ¬ProtectedPhysical p initial base peer) (b : BitVec 8) :
    (findRetire width op).run (patchRAM s peer b) = .ok true (patchRAM t peer b) := by
  let nxt := pc + BitVec.ofNat 64 width
  have ready := (state.putReg .nextPC nxt rfl).frame.stable
  have current := find_profile entry profile ready
  have patched := find_profile entry profile (find_patch_stable ready ram b)
  cases supported with
  | immediate imm src dst kind =>
    exact find_register_retirement_commutes (.inl ⟨_, _, _, _, rfl⟩) atPC step peer b
  | binary a c dst kind =>
    exact find_register_retirement_commutes (.inr (.inl ⟨_, _, _, _, rfl⟩)) atPC step peer b
  | upper imm dst =>
    exact find_register_retirement_commutes (.inr (.inr ⟨_, _, rfl⟩)) atPC step peer b
  | jump imm dst =>
    exact find_branch_retirement_commutes (.inr (.inl ⟨_, _, rfl, grant.jump _ _ rfl⟩))
      atPC step peer b current patched
  | branch imm a c kind =>
    exact find_branch_retirement_commutes (.inl ⟨_, _, _, _, rfl, grant.branch _ _ _ _ rfl⟩)
      atPC step peer b current patched
  | resume imm src dst =>
    exact find_branch_retirement_commutes (.inr (.inr ⟨_, _, _, rfl⟩)) atPC step peer b current patched
  | load imm src dst =>
    obtain ⟨origin, reg, align, region⟩ := grant.word _ _ _ rfl
    apply find_retirement_commutes atPC step peer b
    intro after effect
    exact find_word_load_commutes entry ready ram away b src dst origin imm
      ((decodeGPR_put_pc _ _ _).trans reg) align region effect
  | byte imm src dst =>
    obtain ⟨origin, reg, region⟩ := grant.byte _ _ _ rfl
    apply find_retirement_commutes atPC step peer b
    intro after effect
    exact find_byte_load_commutes entry ready ram away b src dst origin imm
      ((decodeGPR_put_pc _ _ _).trans reg) region effect
  | store imm src dst =>
    obtain ⟨origin, value, word, ptr, region, aligned⟩ := grant.store _ _ _ rfl
    apply find_retirement_commutes atPC step peer b
    intro after effect
    exact find_word_store_commutes entry ready ram away b src dst origin value imm
      ((decodeGPR_put_pc _ _ _).trans ptr) ((decodeGPR_put_pc _ _ _).trans word) aligned region effect

end Discv5.ChallengeNew.RISCV64
