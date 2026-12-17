import Proofs.Discv5LookupStartRISCV64Member

namespace Discv5.LookupStart.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

def activateTrace (base q : Address) :=
  [mark base 38,observe (sitePC base 39) (siteAt 39) (q+32)]

def activate (p : Placement) (base q : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 39) .x5 1
  storedWord p base 39 t (q+32) 1

theorem activate_run {p : Placement} {s : Machine} {base stop q : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 38)) (arg : s.regs.get? .x18 = some q)
    (grant : OrdinaryWordWrite (put (advanceData s (sitePC base 39) .x5 1) .nextPC (fallPC base 39))
      (q+32) (p.physical (q+32))) (aligned : (q+32).toNat % 8 = 0) :
    BodyReplay base stop s (activateTrace base q) (activate p base q s) := by
  let t := advanceData s (sitePC base 39) .x5 1
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 38] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 38 pc
      (.Regidx 0) (.Regidx 5) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 38 39 _ rfl] at run
    exact run
  have dst : t.regs.get? .x18 = some q :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have src : t.regs.get? .x5 = some 1#64 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have addr : effectiveAddress t (siteAt 39) = (q+32) := by
    change (t.regs.get? .x18).getD 0 + 32#64 = _
    rw [dst]
    rfl
  have path := store_dword (region _ kt rfl) 39 (read_put _ _ _)
    (.Regidx 5) (.Regidx 18) 32 q 1 rfl dst src grant aligned
  dsimp only at path
  rw [observed,addr] at path
  exact a.append path

end Discv5.LookupStart.RISCV64
