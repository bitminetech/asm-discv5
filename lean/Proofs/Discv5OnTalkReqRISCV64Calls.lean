import Proofs.Discv5OnTalkReqRISCV64Prepare

namespace Discv5.OnTalkReq.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem advance_other (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (q : Register) (a : q ≠ .PC) (b : q ≠ r) (c : q ≠ .nextPC) :
    (advanceData s pc r v).regs.get? q = s.regs.get? q := by
  unfold advanceData
  rw [read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,read_put_other _ _ _ _ c]

def finishCall (s : Machine) (base work : Address) :=
  let t := advanceData s (sitePC base 15) .x26 work
  called t (childPC base .identifier) (sitePC base 16)

def finishEvents (base : Address) := [mark base 14,mark base 15]

variable {p : Placement} {s : Machine} {base stop work : Address}

theorem finish_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14)) (arg : s.regs.get? .x10 = some work)
    (aligned : Sail.BitVec.access (childPC base .identifier) 0 = 0#1) :
    BodyReplay base stop s (finishEvents base) (finishCall s base work) ∧
      Kept s (finishCall s base work) := by
  let t := advanceData s (sitePC base 15) .x26 work
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 14] t := by
    have run := move_register (region _ (.refl s) rfl) 14 pc (.Regidx 10) (.Regidx 26) work rfl arg
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  have last : BodyReplay base stop t [mark base 15] (finishCall s base work) :=
    call (region _ kt rfl) 15 16 (read_put _ _ _) .identifier (-270) rfl rfl rfl aligned
      (region _ (kept_put kt .nextPC _ rfl) rfl).compressed
  exact ⟨first.append last,kept_put (kept_put (kept_put kt .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.OnTalkReq.RISCV64
