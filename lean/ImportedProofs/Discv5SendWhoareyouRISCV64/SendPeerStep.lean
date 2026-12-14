import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPeerFrame

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM
open Discv5.SendPacket.RISCV64
open Discv5.Reseed.RISCV64 (Populated put_populated)
open Discv5.SetEndpoint.RISCV64 (decodeGPR assignGPR regNumber numberedReg
  assignGPR_run read_gpr_known load_word_result store_word_result)

set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

theorem QueueState.scalarStep {p : Placement} {initial s exec : Machine} {actual : Nat}
    {base code next : Address} {site : Site}
    (entry : Entry p actual initial base) (state : QueueState p initial s)
    (start : s.regs.get? .PC = some (code + BitVec.ofNat 64 site.offset))
    (grant : QueueSiteGrant p initial s code site)
    (allowed : queueDestination site.scalar = true) (supported : QueueScalar site.scalar)
    (effect : (executeScalar site.scalar).run (put s .nextPC
      (code + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) exec) :
    QueueState p initial (put exec .PC next) := by
  let pc := code + BitVec.ofNat 64 site.offset
  let successor := pc + BitVec.ofNat 64 site.encoding.width
  let prep := put s .nextPC successor
  have ready : QueueState p initial prep := state.putReg _ _ rfl
  have atPC : prep.regs.get? .PC = some pc := (read_put_other _ _ _ _ (by decide)).trans start
  have atNext : prep.regs.get? .nextPC = some successor := read_put _ _ _
  obtain ⟨zca, elp⟩ := entry.platform.profile prep ready.frame.stable.1
  change (executeScalar site.scalar).run prep = .ok (.Retire_Success ()) exec at effect
  suffices QueueState p initial exec from this.putReg _ _ rfl
  generalize h : site.scalar = op at allowed supported effect
  cases supported with
  | immediate imm src dst kind => exact ready.immediate (op := kind) (src := src) (imm := imm) (dst := dst) allowed effect
  | binary a b dst kind => exact ready.binary (a := a) (b := b) (op := kind) (dst := dst) allowed effect
  | upper imm dst =>
    change (execute_UTYPE imm dst .LUI).run prep = _ at effect
    simp [execute_UTYPE, assignGPR_run, RETIRE_SUCCESS] at effect
    rw [← effect]
    exact ready.assign dst _ allowed
  | jump imm dst =>
    have jump := Discv5.SetEndpoint.RISCV64.jal_form atPC atNext (grant.jump imm dst h)
      zca (dst := dst) effect
    rw [jump]
    exact (ready.putReg .nextPC _ rfl).assign _ _ allowed
  | branch imm a b kind =>
    obtain ⟨_, _, _, _, branch⟩ := Discv5.SetEndpoint.RISCV64.branch_form atPC
      (grant.branch imm a b kind h) zca (a := a) (b := b) (op := kind) effect
    rw [branch]
    split
    · exact ready.putReg .nextPC _ rfl
    · exact ready
  | resume imm src dst =>
    obtain ⟨_, _, jump⟩ := Discv5.SetEndpoint.RISCV64.jalr_form (src := src) (dst := dst)
      (imm := imm) atNext zca elp effect
    rw [jump]
    exact (ready.putReg .nextPC _ rfl).assign _ _ allowed
  | load imm src dst =>
    obtain ⟨origin, source, aligned, loan⟩ := grant.load imm src dst h
    have known : decodeGPR prep src = some origin :=
      (Discv5.SetEndpoint.RISCV64.decodeGPR_put_pc _ _ _).trans source
    have read := queue_load_word entry ready.frame.stable src origin imm known loan aligned
    have result := load_word_result imm src dst _ read
    rw [(EStateM.Result.ok.inj (effect.symm.trans result)).2]
    exact ready.assign dst _ allowed
  | store imm src dst =>
    obtain ⟨origin, value, source, target, aligned, loan⟩ := grant.store imm src dst h
    have read : decodeGPR prep src = some value :=
      (Discv5.SetEndpoint.RISCV64.decodeGPR_put_pc _ _ _).trans source
    have addr : decodeGPR prep dst = some origin :=
      (Discv5.SetEndpoint.RISCV64.decodeGPR_put_pc _ _ _).trans target
    have permit := entry.platform.writeWord prep ready.frame.stable _ loan aligned
    have result := store_word_result src dst imm permit aligned addr read rfl
    rw [(EStateM.Result.ok.inj (effect.symm.trans result)).2]
    exact ⟨ready.frame.writeWord entry loan aligned, ready.live⟩

theorem QueueState.step {p : Placement} {initial s t : Machine} {actual : Nat}
    {base stop : Address} {site : Site}
    (entry : Entry p actual initial base) (state : QueueState p initial s)
    (step : QueueRetirement p initial s t base stop site) : QueueState p initial t := by
  obtain ⟨exec, next, effect, _, rfl⟩ := body_execute_before_retire step.inside step.pc step.retire
  exact state.scalarStep entry step.pc step.grant (queue_destination step.inside)
    (queue_scalar_supported step.inside) effect

end Discv5.SendWhoareyou.RISCV64
