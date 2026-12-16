import Proofs.Discv5PacketEncodeRISCV64Tags

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Discv5.SetEndpoint.RISCV64 (branchTaken)

theorem identity_path (region : RouteReady linked p s base stop) {flag : Address}
    (pc : s.regs.get? .PC = some (sitePC linked base 69))
    (code : s.regs.get? .x22 = some flag) :
    let u := advanceData s (base+204#64) .x17 1#64
    let next : SiteIndex := if flag = 1#64 then 93 else 71
    let t := branchState u (sitePC linked base next)
    BodyReplay linked base stop s [(s,siteAt linked 69),(u,siteAt linked 70)] t ∧
    t.regs.get? .PC = some (sitePC linked base next) ∧ Routing s t := by
  let u := advanceData s (base+204#64) .x17 1#64
  have prior : Routing s u := .data .entry _ .x17 _ (by decide)
  have first : BodyReplay linked base stop s [(s,siteAt linked 69)] u := by
    have run := add_register_immediate (region _ .entry) 69 pc (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have rhs : u.regs.get? .x17 = some 1#64 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have last := branch_path region prior 70 93 71 (read_put _ _ _) (.Regidx 22) (.Regidx 17) 80 .BEQ rfl
    flag 1 ((prior.keeps .x22 (by decide)).trans code) rhs (decide (flag = 1#64))
    (by apply Bool.eq_iff_iff.mpr; simp [branchTaken]) rfl rfl
  simp only [decide_eq_true_eq] at last
  exact ⟨first.append last,read_put _ _ _,.branch prior _⟩

theorem afterSender_path (region : RouteReady linked p s base stop) {flag : Address}
    (pc : s.regs.get? .PC = some (sitePC linked base 74))
    (code : s.regs.get? .x22 = some flag) :
    let u := advanceData s (base+222#64) .x17 2#64
    let next : SiteIndex := if flag ≠ 2#64 then 99 else 76
    let t := branchState u (sitePC linked base next)
    BodyReplay linked base stop s [(s,siteAt linked 74),(u,siteAt linked 75)] t ∧
    t.regs.get? .PC = some (sitePC linked base next) ∧ Routing s t := by
  let u := advanceData s (base+222#64) .x17 2#64
  have prior : Routing s u := .data .entry _ .x17 _ (by decide)
  have first : BodyReplay linked base stop s [(s,siteAt linked 74)] u := by
    have run := add_register_immediate (region _ .entry) 74 pc (.Regidx 0) (.Regidx 17) 2 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have rhs : u.regs.get? .x17 = some 2#64 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have last := branch_path region prior 75 99 76 (read_put _ _ _) (.Regidx 22) (.Regidx 17) 80 .BNE rfl
    flag 2 ((prior.keeps .x22 (by decide)).trans code) rhs (decide (flag ≠ 2#64))
    (by apply Bool.eq_iff_iff.mpr; simp [branchTaken]) rfl rfl
  simp only [decide_eq_true_eq] at last
  exact ⟨first.append last,read_put _ _ _,.branch prior _⟩

theorem sealChoice_path (region : RouteReady linked p s base stop) {flag : Address}
    (pc : s.regs.get? .PC = some (sitePC linked base 137))
    (code : s.regs.get? .x22 = some flag) :
    let u := advanceData s (base+428#64) .x17 1#64
    let next : SiteIndex := if flag = 1#64 then 156 else 139
    let t := branchState u (sitePC linked base next)
    BodyReplay linked base stop s [(s,siteAt linked 137),(u,siteAt linked 138)] t ∧
    t.regs.get? .PC = some (sitePC linked base next) ∧ Routing s t := by
  let u := advanceData s (base+428#64) .x17 1#64
  have prior : Routing s u := .data .entry _ .x17 _ (by decide)
  have first : BodyReplay linked base stop s [(s,siteAt linked 137)] u := by
    have run := add_register_immediate (region _ .entry) 137 pc (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have rhs : u.regs.get? .x17 = some 1#64 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have last := branch_path region prior 138 156 139 (read_put _ _ _) (.Regidx 22) (.Regidx 17) 64 .BEQ rfl
    flag 1 ((prior.keeps .x22 (by decide)).trans code) rhs (decide (flag = 1#64))
    (by apply Bool.eq_iff_iff.mpr; simp [branchTaken]) rfl rfl
  simp only [decide_eq_true_eq] at last
  exact ⟨first.append last,read_put _ _ _,.branch prior _⟩

end Discv5.PacketEncode.RISCV64
