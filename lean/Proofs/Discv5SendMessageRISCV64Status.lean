import Proofs.Discv5SendMessageRISCV64FinalCalls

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


def statusTarget (status : Address) : SiteIndex := if status = 0#64 then 94 else 97

def statusTrace (base : Address) := [mark base 93]

def statusBranch (base status : Address) (s : Machine) := branchState s (sitePC base (statusTarget status))

theorem status_branch {p : Placement} {s : Machine} {base stop status : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 93)) (reg : s.regs.get? .x10 = some status) :
    BodyReplay base stop s (statusTrace base) (statusBranch base status s) ∧ Kept s (statusBranch base status s) ∧
    (statusBranch base status s).regs.get? .PC = some (sitePC base (statusTarget status)) := by
  have edge : sitePC base 93 + (10#13).signExtend 64 = sitePC base 97 := pc_add base 93 97 _ rfl
  have fall : fallPC base 93 = sitePC base 94 := pc_add base 93 94 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 93) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 93 pc next.compressed
    (.Regidx 10) (.Regidx 0) 10#13 .BNE rfl status 0#64 reg rfl (by rw [edge]; exact site_even next 97)
  dsimp only at path
  rw [edge,fall] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold statusBranch statusTarget
  by_cases ok : status = 0#64
  · rw [if_pos ok]
    rw [if_neg (by simp [branchTaken,ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_pos (by simp [branchTaken,ok])] at path
    exact path

def returnPtr (s : Machine) (base head : Address) :=
  advanceData s (sitePC base 98) .x10 (head + 16)

theorem nonce_pointer {p : Placement} {s : Machine} {base head stop : Address}
    (ready : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 97))
    (header : s.regs.get? .x20 = some head) :
    let t := returnPtr s base head
    BodyReplay base stop s [mark base 97] t ∧ Kept s t ∧
    t.regs.get? .PC = some (sitePC base 98) ∧ t.regs.get? .x10 = some (head+16) := by
  have run := add_register_immediate ready 97 pc (.Regidx 20) (.Regidx 10) 16 head rfl header
  rw [registerStep,fallPC,pc_add _ 97 98 _ rfl] at run
  exact ⟨run,advance_kept (.refl s) _ _ _ rfl,read_put _ _ _,advance_value _ _ _ _ (by decide)⟩

end Discv5.SendMessage.RISCV64
