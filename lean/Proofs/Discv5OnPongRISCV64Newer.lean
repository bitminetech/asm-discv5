import Proofs.Discv5OnPongRISCV64Version
namespace Discv5.OnPong.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def staleNext (pos endAt : Address) : SiteIndex :=
  if decide (endAt.toNat ≤ pos.toNat) then 99 else 93

def staleState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (staleNext pos endAt))

def staleTrace (base : Address) := [mark base 92]

theorem stale_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 92)) (count : s.regs.get? .x5 = some pos) (bound : s.regs.get? .x18 = some endAt) :
    BodyReplay base stop s (staleTrace base) (staleState base pos endAt s) ∧
      Kept s (staleState base pos endAt s) := by
  have edge : sitePC base 92 + ((20) : BitVec 13).signExtend 64 = sitePC base 99 :=
    pc_add base 92 99 _ rfl
  have fall : fallPC base 92 = sitePC base 93 := pc_add base 92 93 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 92) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 92 pc next.compressed
    (.Regidx 5) (.Regidx 18) (20) .BGEU rfl pos endAt count bound (by rw [edge]; exact site_even next 99)
  dsimp only at path
  have pick : branchTaken .BGEU pos endAt = decide (endAt.toNat ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold staleState staleNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnPong.RISCV64
