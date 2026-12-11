import Proofs.Discv5NodeAddRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64RootPeer
import Proofs.Discv5NodeAddRISCV64Identity

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SetEndpoint.RISCV64 (branchTaken)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

private def saveCompareSite : SiteIndex := ⟨26, by decide⟩
private def defaultResultSite : SiteIndex := ⟨27, by decide⟩
private def rejectSelfSite : SiteIndex := ⟨28, by decide⟩

def afterComparison (t : Machine) (base : Address) (compared : Address) : Machine :=
  let a := registerStep base saveCompareSite t (.Regidx 5) compared
  let b := registerStep base defaultResultSite a (.Regidx 10) 0#64
  branchState b (if compared ≠ 0#64 then base + 324#64 else base + 72#64)

def identityBranchTrace (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [quietEvent base saveCompareSite, quietEvent base defaultResultSite, quietEvent base rejectSelfSite]

theorem after_comparison {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (resumePC base 60))
    (compared : Address) (value : t.regs.get? .x10 = some compared)
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    let u := afterComparison t base compared
    (∃ trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length = 3 ∧ trace = identityBranchTrace base) ∧
    Frame p s u ∧ u.regs.get? .PC = some (if compared ≠ 0#64 then base + 324#64 else base + 72#64) ∧
    u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem ∧
    (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x26 → u.regs.get? r = t.regs.get? r) := by
  let a := registerStep base saveCompareSite t (.Regidx 5) compared
  let b := registerStep base defaultResultSite a (.Regidx 10) 0#64
  let target : Address := if compared ≠ 0#64 then base + 324#64 else base + 72#64
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have fb : Frame p s b := register_frame fa _ _ (by decide)
  have pa : a.regs.get? .PC = some (sitePC base defaultResultSite) := by
    have h : fallPC base saveCompareSite = sitePC base defaultResultSite := by
      change base + 64#64 + 2#64 = base + 66#64
      rw [BitVec.add_assoc]; rfl
    exact (register_pc _ _ _ _ _).trans (congrArg some h)
  have pb : b.regs.get? .PC = some (sitePC base rejectSelfSite) := by
    have h : fallPC base defaultResultSite = sitePC base rejectSelfSite := by
      change base + 66#64 + 2#64 = base + 68#64
      rw [BitVec.add_assoc]; rfl
    exact (register_pc _ _ _ _ _).trans (congrArg some h)
  have a5 : a.regs.get? .x5 = some compared := by
    change (put (put (put t .nextPC _) .x5 _) .PC _).regs.get? .x5 = _
    rw [read_put_other _ _ _ _ (by decide), read_put]
  have b5 : b.regs.get? .x5 = some compared := by
    unfold b
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact a5
  have b10 : b.regs.get? .x10 = some 0#64 := by
    change (put (put (put a .nextPC _) .x10 _) .PC _).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide), read_put]
  have jump : sitePC base rejectSelfSite + (256 : BitVec 13).signExtend 64 = sitePC base restoreStart := by
    change base + 68#64 + 256#64 = base + 324#64
    rw [BitVec.add_assoc]; rfl
  have fall : fallPC base rejectSelfSite = base + 72#64 := by
    change base + 68#64 + 4#64 = base + 72#64
    rw [BitVec.add_assoc]; rfl
  have selected : (if branchTaken .BNE compared 0 then
      sitePC base rejectSelfSite + (256 : BitVec 13).signExtend 64 else fallPC base rejectSelfSite) = target := by
    rw [jump, fall]
    by_cases eq : compared = 0#64 <;> simp [target,branchTaken,eq] <;> rfl
  have move := move_register entry frame saveCompareSite pc (.Regidx 10) (.Regidx 5) compared rfl value
  have clear := add_register_immediate entry fa defaultResultSite pa (.Regidx 0) (.Regidx 10) 0 0 rfl rfl
  have branch := branch_register entry fb rejectSelfSite pb (.Regidx 5) (.Regidx 0) 256 .BNE rfl compared 0
    b5 rfl (jump.symm ▸ site_aligned entry restoreStart)
  dsimp only at branch
  rw [selected] at branch
  have aSP : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have bSP : b.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans aSP
  have nextSP : (branchState b target).regs.get? .x2 = some (localStack s).base := by
    unfold branchState
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    exact bSP
  have whole := SafeReplay.callerLocal entry saveCompareSite frame sp pc rfl rfl move
    (SafeReplay.callerLocal entry defaultResultSite fa aSP pa rfl rfl clear
      (SafeReplay.callerLocal entry rejectSelfSite fb bSP pb rfl rfl branch
        (.done ⟨stack_at_depth entry (n := 144) (by decide) nextSP,branch_frame fb _⟩)))
  have peers := PeerReplay.callerLocal entry saveCompareSite frame pc rfl rfl move
    (PeerReplay.callerLocal entry defaultResultSite fa pa rfl rfl clear
      (PeerReplay.callerLocal entry rejectSelfSite fb pb rfl rfl branch (.done _)))
  refine ⟨⟨_, ⟨whole,peers⟩,rfl,rfl⟩, branch_frame fb _, read_put _ _ _,
    (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans b10), ?_, ?_⟩
  · change b.mem = t.mem
    unfold b a
    simp only [register_memory]
  · intro r kept
    rcases kept with rfl | rfl | rfl | rfl <;>
      simp only [afterComparison, branchState] <;>
      rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

end Discv5.NodeAdd.RISCV64
