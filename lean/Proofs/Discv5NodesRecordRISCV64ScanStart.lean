import Proofs.Discv5NodesRecordRISCV64ShortRead

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000


def scanStartTrace (base req : Address) :=
  [observe (sitePC base 80) (siteAt 80) (req+136#64),mark base 81]

def scanStart (p : Placement) (s : Machine) (base req : Address) :=
  let a := advanceData s (sitePC base 81) .x6 (((view p s).byteAt (req+136#64)).zeroExtend 64)
  advanceData a (sitePC base 82) .x7 (req+140#64)

theorem scan_start {p : Placement} {s : Machine} {base stop req : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 80)) (request : s.regs.get? .x18 = some req)
    (grant : ByteRead p (put s .nextPC (fallPC base 80)) (req+136#64)) :
    BodyReplay base stop s (scanStartTrace base req) (scanStart p s base req) ∧
    Kept s (scanStart p s base req) ∧
    (scanStart p s base req).regs.get? .PC = some (sitePC base 82) := by
  let a := advanceData s (sitePC base 81) .x6 (((view p s).byteAt (req+136#64)).zeroExtend 64)
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have r80 : BodyReplay base stop s [observe (sitePC base 80) (siteAt 80) (req+136#64)] a := by
    have run := load_byte (region s (.refl s) rfl) 80 pc (.Regidx 18) (.Regidx 6) 136 req rfl request grant
    have addr : effectiveAddress s (siteAt 80) = req+136#64 := by
      change (s.regs.get? .x18).getD 0 + (136 : BitVec 12).signExtend 64 = _
      rw [request]; rfl
    dsimp only at run
    rw [observed,addr,registerStep,fallPC,pc_add _ 80 81 _ rfl] at run
    exact run
  have r81 : BodyReplay base stop a [mark base 81] (scanStart p s base req) := by
    have rq : a.regs.get? .x18 = some req :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans request
    have run := add_register_immediate (region a ka rfl) 81 (read_put _ _ _)
      (.Regidx 18) (.Regidx 7) 140 req rfl rq
    rw [registerStep,fallPC,pc_add _ 81 82 _ rfl] at run
    exact run
  exact ⟨r80.append r81,advance_kept ka _ _ _ rfl,read_put _ _ _⟩

end Discv5.NodesRecord.RISCV64
