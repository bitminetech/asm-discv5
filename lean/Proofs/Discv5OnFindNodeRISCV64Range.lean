import Proofs.Discv5OnFindNodeRISCV64ScanBounds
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

def tooFarNext (pos : Address) : SiteIndex :=
  if decide (256 < pos.toNat) then 33 else 44

def tooFarState (base pos : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 43) .x17 256) (sitePC base (tooFarNext pos))

def tooFarTrace (base : Address) := [mark base 42,mark base 43]

theorem tooFar_run {p : Placement} {s : Machine} {base stop pos : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 42)) (count : s.regs.get? .x22 = some pos) :
    BodyReplay base stop s (tooFarTrace base) (tooFarState base pos s) ∧
      Kept s (tooFarState base pos s) := by
  let t := advanceData s (sitePC base 43) .x17 256
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 42] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 42 pc
      (.Regidx 0) (.Regidx 17) 256 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 42 43 _ rfl] at run
    exact run
  have idx : t.regs.get? .x22 = some pos :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans count
  have h : t.regs.get? .x17 = some 256#64 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 43 + ((-32) : BitVec 13).signExtend 64 = sitePC base 33 :=
    pc_add base 43 33 _ rfl
  have fall : fallPC base 43 = sitePC base 44 := pc_add base 43 44 _ rfl
  have next := region _ (kept_put kt .nextPC (fallPC base 43) rfl) rfl
  have path := branch_register (region t kt rfl) 43 (read_put _ _ _) next.compressed
    (.Regidx 17) (.Regidx 22) (-32) .BLTU rfl 256#64 pos h idx (by rw [edge]; exact site_even next 33)
  dsimp only at path
  have pick : branchTaken .BLTU 256#64 pos = decide (256 < pos.toNat) := by
    simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt]
    omega
  rw [edge,fall,pick] at path
  refine ⟨a.append ?_,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩
  unfold tooFarState tooFarNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnFindNode.RISCV64
