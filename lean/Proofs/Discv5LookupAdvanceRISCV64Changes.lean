import Proofs.Discv5LookupAdvanceRISCV64Limit

namespace Discv5.LookupAdvance.RISCV64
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

def markPendingTrace (base q : Address) :=
  [mark base 62,observe (sitePC base 63) (siteAt 63) (q+104)]

def markPending (p : Placement) (base q : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 63) .x5 1
  storedWord p base 63 t (q+104) 1

theorem markPending_run {p : Placement} {s : Machine} {base stop q : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 62)) (arg : s.regs.get? .x20 = some q)
    (grant : OrdinaryWordWrite (put (advanceData s (sitePC base 63) .x5 1) .nextPC (fallPC base 63))
      (q+104) (p.physical (q+104))) (aligned : (q+104).toNat % 8 = 0) :
    BodyReplay base stop s (markPendingTrace base q) (markPending p base q s) := by
  let t := advanceData s (sitePC base 63) .x5 1
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 62] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 62 pc
      (.Regidx 0) (.Regidx 5) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 62 63 _ rfl] at run
    exact run
  have dst : t.regs.get? .x20 = some q :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have src : t.regs.get? .x5 = some 1#64 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have addr : effectiveAddress t (siteAt 63) = (q+104) := by
    change (t.regs.get? .x20).getD 0 + 104#64 = _
    rw [dst]
    rfl
  have path := store_dword (region _ kt rfl) 63 (read_put _ _ _)
    (.Regidx 5) (.Regidx 20) 104 q 1 rfl dst src grant aligned
  dsimp only at path
  rw [observed,addr] at path
  exact a.append path

def deactivateTrace (base q : Address) :=
  [observe (sitePC base 71) (siteAt 71) (q+32)]

def deactivate (p : Placement) (base q : Address) (s : Machine) :=
  storedWord p base 71 s (q+32) 0

theorem deactivate_run {p : Placement} {s : Machine} {base stop q : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 71)) (arg : s.regs.get? .x9 = some q)
    (grant : OrdinaryWordWrite (put s .nextPC (fallPC base 71))
      (q+32) (p.physical (q+32))) (aligned : (q+32).toNat % 8 = 0) :
    BodyReplay base stop s (deactivateTrace base q) (deactivate p base q s) := by
  have addr : effectiveAddress s (siteAt 71) = (q+32) := by
    change (s.regs.get? .x9).getD 0 + 32#64 = _
    rw [arg]
    rfl
  have path := store_dword (region _ (.refl s) rfl) 71 pc
    (.Regidx 0) (.Regidx 9) 32 q 0 rfl arg rfl grant aligned
  dsimp only at path
  rw [observed,addr] at path
  exact path

end Discv5.LookupAdvance.RISCV64
