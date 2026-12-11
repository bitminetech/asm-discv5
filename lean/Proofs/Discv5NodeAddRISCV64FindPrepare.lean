import Proofs.Discv5NodeAddRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64IdentityBranch

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

private def findScratchSite : SiteIndex := ⟨29, by decide⟩
private def findIdSite : SiteIndex := ⟨30, by decide⟩
private def findCallSite : SiteIndex := ⟨31, by decide⟩

def findEntered (s t : Machine) (base : Address) : Machine :=
  let a := registerStep base findScratchSite t (.Regidx 10) (scratchBase s)
  let b := registerStep base findIdSite a (.Regidx 11) (enrBase s)
  entered base .find 76 b

def findPrepareTrace (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [quietEvent base findScratchSite, quietEvent base findIdSite, quietEvent base findCallSite]

theorem find_prepared {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (base + 72#64))
    (scratch : t.regs.get? .x26 = some (scratchBase s))
    (record : t.regs.get? .x9 = some (enrBase s))
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    let u := findEntered s t base
    (∃ trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length = 3 ∧ trace = findPrepareTrace base) ∧
    Frame p s u ∧ u.regs.get? .PC = some (childPC base .find) ∧
      u.regs.get? .x1 = some (resumePC base 76) ∧ u.mem = t.mem := by
  let a := registerStep base findScratchSite t (.Regidx 10) (scratchBase s)
  let b := registerStep base findIdSite a (.Regidx 11) (enrBase s)
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have fb : Frame p s b := register_frame fa _ _ (by decide)
  have pa : a.regs.get? .PC = some (sitePC base findIdSite) := by
    have eq : fallPC base findScratchSite = sitePC base findIdSite := by
      change base + 72#64 + 2#64 = base + 74#64
      rw [BitVec.add_assoc]; rfl
    exact (register_pc _ _ _ _ _).trans (congrArg some eq)
  have pb : b.regs.get? .PC = some (sitePC base findCallSite) := by
    have eq : fallPC base findIdSite = sitePC base findCallSite := by
      change base + 74#64 + 2#64 = base + 76#64
      rw [BitVec.add_assoc]; rfl
    exact (register_pc _ _ _ _ _).trans (congrArg some eq)
  have a9 : a.regs.get? .x9 = some (enrBase s) := by
    unfold a
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact record
  have setContext := move_register entry frame findScratchSite pc (.Regidx 26) (.Regidx 10) _ rfl scratch
  have setNeedle := move_register entry fa findIdSite pa (.Regidx 9) (.Regidx 11) _ rfl a9
  obtain ⟨call, post, loc, link, mem⟩ := invoke entry fb findCallSite pb .find (-860) rfl rfl rfl
  have aSP : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have bSP : b.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans aSP
  have endSP : (findEntered s t base).regs.get? .x2 = some (localStack s).base := by
    unfold findEntered entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    exact bSP
  have all := SafeReplay.callerLocal entry findScratchSite frame sp pc rfl rfl setContext
    (SafeReplay.callerLocal entry findIdSite fa aSP pa rfl rfl setNeedle
      (SafeReplay.callerLocal entry findCallSite fb bSP pb rfl rfl call (.done
        ⟨stack_at_depth entry (n := 144) (by decide) endSP,post⟩)))
  have peers := PeerReplay.callerLocal entry findScratchSite frame pc rfl rfl setContext
    (PeerReplay.callerLocal entry findIdSite fa pa rfl rfl setNeedle
      (PeerReplay.callerLocal entry findCallSite fb pb rfl rfl call (.done _)))
  exact ⟨⟨_, ⟨all,peers⟩,rfl,rfl⟩, post, loc, link, mem.trans ((register_memory _ _ _ _ _).trans (register_memory _ _ _ _ _))⟩

theorem find_registers {s t : Machine} {base : Address}
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    let u := findEntered s t base
    u.regs.get? .x2 = some (localStack s).base ∧ u.regs.get? .x10 = some (scratchBase s) ∧
      u.regs.get? .x11 = some (enrBase s) := by
  simp only [findEntered, entered]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
  · rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp
  · rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [registerStep, read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · rw [registerStep, read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _

theorem find_keeps {s t : Machine} {base : Address} (r : Register)
    (kept : r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x26) :
    (findEntered s t base).regs.get? r = t.regs.get? r := by
  rcases kept with rfl | rfl | rfl | rfl <;>
    simp only [findEntered, entered] <;>
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

end Discv5.NodeAdd.RISCV64
