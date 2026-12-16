import Proofs.Discv5NodesRecordRISCV64Port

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


def distanceTrace (base : Address) :=
  [mark base 75,
   mark base 76,
   mark base 77,
   mark base 78,mark base 79]

def sendDistance (l : Layout) (base : Address) (s : Machine) :=
  let t76 := advanceData s (sitePC base 76) .x10 l.request.base
  let t77 := advanceData t76 (sitePC base 77) .x17 4096#64
  let t78 := advanceData t77 (sitePC base 78) .x17 2264#64
  let t79 := advanceData t78 (sitePC base 79) .x11 l.output.base
  called t79 (childPC base .distance) (sitePC base 80)

theorem send_distance {l : Layout} {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 75))
    (work : s.regs.get? .x26 = some l.workspace.base)
    (request : s.regs.get? .x18 = some l.request.base)
    (aligned : Sail.BitVec.access (childPC base .distance) 0 = 0#1) :
    BodyReplay base stop s (distanceTrace base) (sendDistance l base s) ∧
    Kept s (sendDistance l base s) := by
  let t76 := advanceData s (sitePC base 76) .x10 l.request.base
  let t77 := advanceData t76 (sitePC base 77) .x17 4096#64
  let t78 := advanceData t77 (sitePC base 78) .x17 2264#64
  let t79 := advanceData t78 (sitePC base 79) .x11 l.output.base
  have k76 : Kept s t76 := advance_kept (.refl s) _ _ _ rfl
  have k77 : Kept s t77 := advance_kept k76 _ _ _ rfl
  have k78 : Kept s t78 := advance_kept k77 _ _ _ rfl
  have k79 : Kept s t79 := advance_kept k78 _ _ _ rfl
  have r75 : BodyReplay base stop s [mark base 75] t76 := by
    have reg75_18 : s.regs.get? .x18 = some l.request.base := by
      exact request
    have run := move_register (region _ (.refl s) rfl) 75 pc
      (.Regidx 18) (.Regidx 10) l.request.base rfl reg75_18
    rw [registerStep,fallPC,pc_add _ 75 76 _ rfl] at run
    exact run
  have r76 : BodyReplay base stop t76 [mark base 76] t77 := by
    let z := put (put t76 .nextPC (fallPC base 76)) .x17 4096#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 76).scalar).run
        (put t76 .nextPC (fallPC base 76)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 76) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (region _ k76 rfl) 76 (read_put _ _ _) eff next
    unfold z at run
    rw [fallPC,pc_add _ 76 77 _ rfl] at run
    exact run
  have r77 : BodyReplay base stop t77 [mark base 77] t78 := by
    have reg77_17 : t77.regs.get? .x17 = some 4096#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ k77 rfl) 77 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1832) 4096#64 rfl reg77_17
    rw [registerStep,fallPC,pc_add _ 77 78 _ rfl] at run
    exact run
  have r78 : BodyReplay base stop t78 [mark base 78] t79 := by
    have reg78_26 : t78.regs.get? .x26 = some l.workspace.base := by
      unfold t78 t77 t76
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact work
    have reg78_17 : t78.regs.get? .x17 = some 2264#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_registers (region _ k78 rfl) 78 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 11) l.workspace.base 2264#64 rfl reg78_26 reg78_17
    rw [registerStep,fallPC,pc_add _ 78 79 _ rfl] at run
    exact run
  have r79 : BodyReplay base stop t79 [mark base 79] (sendDistance l base s) :=
    call (region _ k79 rfl) 79 80 (read_put _ _ _) .distance (-13180) rfl rfl rfl aligned
      (region _ (kept_put k79 .nextPC _ rfl) rfl).compressed
  exact ⟨r75.append (r76.append (r77.append ((r78.append r79)))),
    kept_put (kept_put (kept_put k79 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.NodesRecord.RISCV64
