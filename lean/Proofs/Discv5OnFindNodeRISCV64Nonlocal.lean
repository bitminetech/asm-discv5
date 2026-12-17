import Proofs.Discv5OnFindNodeRISCV64Kind

namespace Discv5.OnFindNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def remoteNodeTarget (answer : Address) : SiteIndex := if !(answer == 0#64) then 83 else 75
def remoteNodeTrace (base : Address) := [mark base 74]
def remoteNodeState (base answer : Address) (s : Machine) := branchState s (sitePC base (remoteNodeTarget answer))

theorem remoteNode_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 74))
    (arg : s.regs.get? .x22 = some answer) :
    BodyReplay base stop s (remoteNodeTrace base) (remoteNodeState base answer s) ∧ Kept s (remoteNodeState base answer s) := by
  have edge : sitePC base 74 + (28 : BitVec 13).signExtend 64 = sitePC base 83 :=
    pc_add base 74 83 _ rfl
  have fall : fallPC base 74 = sitePC base 75 := pc_add base 74 75 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 74) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 74 pc next.compressed
    (.Regidx 22) (.Regidx 0) 28 .BNE rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 83)
  dsimp only at path
  have pick : branchTaken .BNE answer 0#64 = !(answer == 0#64) := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold remoteNodeState remoteNodeTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnFindNode.RISCV64
