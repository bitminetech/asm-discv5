import Proofs.Discv5SendMessageRISCV64Status

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000


def sessionTarget (status : Address) : SiteIndex := if status ≠ 0#64 then 34 else 53

def sessionBranchTrace (base : Address) := [mark base 33]

def sessionBranch (base status : Address) (s : Machine) := branchState s (sitePC base (sessionTarget status))

theorem session_branch {p : Placement} {s : Machine} {base stop status : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33)) (reg : s.regs.get? .x19 = some status) :
    BodyReplay base stop s (sessionBranchTrace base) (sessionBranch base status s) ∧ Kept s (sessionBranch base status s) ∧
    (sessionBranch base status s).regs.get? .PC = some (sitePC base (sessionTarget status)) := by
  have edge : sitePC base 33 + (64#13).signExtend 64 = sitePC base 53 := pc_add base 33 53 _ rfl
  have fall : fallPC base 33 = sitePC base 34 := pc_add base 33 34 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 33) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 33 pc next.compressed
    (.Regidx 19) (.Regidx 0) 64#13 .BEQ rfl status 0#64 reg rfl (by rw [edge]; exact site_even next 53)
  dsimp only at path
  rw [edge,fall] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold sessionBranch sessionTarget
  by_cases ok : status ≠ 0#64
  · rw [if_pos ok]
    rw [if_neg (by simp [branchTaken,ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_pos (by simp [branchTaken,(show status = 0#64 from Classical.byContradiction ok)])] at path
    exact path

def saveSlot (base slot : Address) (s : Machine) := advanceData s (sitePC base 33) .x19 slot

theorem save_slot {p : Placement} {s : Machine} {base stop slot : Address}
    (ready : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 32))
    (pointer : s.regs.get? .x10 = some slot) :
    let t := saveSlot base slot s
    BodyReplay base stop s [mark base 32] t ∧ Kept s t ∧
      t.regs.get? .PC = some (sitePC base 33) ∧ t.regs.get? .x19 = some slot := by
  have run := move_register ready 32 pc (.Regidx 10) (.Regidx 19) slot rfl pointer
  rw [registerStep,fallPC,pc_add _ 32 33 _ rfl] at run
  exact ⟨run,advance_kept (.refl s) _ _ _ rfl,read_put _ _ _,advance_value _ _ _ _ (by decide)⟩

end Discv5.SendMessage.RISCV64
