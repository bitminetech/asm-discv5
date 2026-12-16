import Proofs.Discv5NodesRecordRISCV64Prelude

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


def statusTarget (status : Address) : SiteIndex := if status = 0#64 then 61 else 133

def selectTrace (base : Address) := [mark base 60]

def selectedStatus (base status : Address) (s : Machine) := branchState s (sitePC base (statusTarget status))

theorem select_run {p : Placement} {s : Machine} {base stop status : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 60)) (reg : s.regs.get? .x10 = some status) :
    BodyReplay base stop s (selectTrace base) (selectedStatus base status s) ∧ Kept s (selectedStatus base status s) ∧
    (selectedStatus base status s).regs.get? .PC = some (sitePC base (statusTarget status)) := by
  have edge : sitePC base 60 + (240#13).signExtend 64 = sitePC base 133 := pc_add base 60 133 _ rfl
  have fall : fallPC base 60 = sitePC base 61 := pc_add base 60 61 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 60) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 60 pc next.compressed
    (.Regidx 10) (.Regidx 0) 240#13 .BNE rfl status 0#64 reg rfl (by rw [edge]; exact site_even next 133)
  dsimp only at path
  rw [edge,fall] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold selectedStatus statusTarget
  by_cases ok : status = 0#64
  · rw [if_pos ok]
    rw [if_neg (by simp [branchTaken,ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_pos (by simp [branchTaken,ok])] at path
    exact path

def endpointTrace (base : Address) := [mark base 61,mark base 62,mark base 63,
  mark base 64,mark base 65,mark base 66,mark base 67]

def sendEndpoint (l : Layout) (base : Address) (s : Machine) :=
  let t62 := advanceData s (sitePC base 62) .x17 4096#64
  let t63 := advanceData t62 (sitePC base 63) .x17 2264#64
  let t64 := advanceData t63 (sitePC base 64) .x10 l.output.base
  let t65 := advanceData t64 (sitePC base 65) .x17 12288#64
  let t66 := advanceData t65 (sitePC base 66) .x17 13240#64
  let t67 := advanceData t66 (sitePC base 67) .x11 (l.workspace.base+13240#64)
  called t67 (childPC base .endpoint) (sitePC base 68)

theorem send_endpoint {l : Layout} {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 61))
    (work : s.regs.get? .x26 = some l.workspace.base)
    (aligned : Sail.BitVec.access (childPC base .endpoint) 0 = 0#1) :
    BodyReplay base stop s (endpointTrace base) (sendEndpoint l base s) ∧
    Kept s (sendEndpoint l base s) := by
  let t62 := advanceData s (sitePC base 62) .x17 4096#64
  let t63 := advanceData t62 (sitePC base 63) .x17 2264#64
  let t64 := advanceData t63 (sitePC base 64) .x10 l.output.base
  let t65 := advanceData t64 (sitePC base 65) .x17 12288#64
  let t66 := advanceData t65 (sitePC base 66) .x17 13240#64
  let t67 := advanceData t66 (sitePC base 67) .x11 (l.workspace.base+13240#64)
  have k62 : Kept s t62 := advance_kept (.refl s) _ _ _ rfl
  have k63 : Kept s t63 := advance_kept k62 _ _ _ rfl
  have k64 : Kept s t64 := advance_kept k63 _ _ _ rfl
  have k65 : Kept s t65 := advance_kept k64 _ _ _ rfl
  have k66 : Kept s t66 := advance_kept k65 _ _ _ rfl
  have k67 : Kept s t67 := advance_kept k66 _ _ _ rfl
  have r61 : BodyReplay base stop s [mark base 61] t62 := by
    let z := put (put s .nextPC (fallPC base 61)) .x17 4096#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 61).scalar).run
        (put s .nextPC (fallPC base 61)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 61) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (region _ (.refl s) rfl) 61 pc eff next
    unfold z at run
    rw [fallPC,pc_add _ 61 62 _ rfl] at run
    exact run
  have r62 : BodyReplay base stop t62 [mark base 62] t63 := by
    have reg62_17 : t62.regs.get? .x17 = some 4096#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ k62 rfl) 62 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1832) 4096#64 rfl reg62_17
    rw [registerStep,fallPC,pc_add _ 62 63 _ rfl] at run
    exact run
  have r63 : BodyReplay base stop t63 [mark base 63] t64 := by
    have reg63_26 : t63.regs.get? .x26 = some l.workspace.base := by
      unfold t63 t62
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact work
    have reg63_17 : t63.regs.get? .x17 = some 2264#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_registers (region _ k63 rfl) 63 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 10) l.workspace.base 2264#64 rfl reg63_26 reg63_17
    rw [registerStep,fallPC,pc_add _ 63 64 _ rfl] at run
    exact run
  have r64 : BodyReplay base stop t64 [mark base 64] t65 := by
    let z := put (put t64 .nextPC (fallPC base 64)) .x17 12288#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 64).scalar).run
        (put t64 .nextPC (fallPC base 64)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 64) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (region _ k64 rfl) 64 (read_put _ _ _) eff next
    unfold z at run
    rw [fallPC,pc_add _ 64 65 _ rfl] at run
    exact run
  have r65 : BodyReplay base stop t65 [mark base 65] t66 := by
    have reg65_17 : t65.regs.get? .x17 = some 12288#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ k65 rfl) 65 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) 952 12288#64 rfl reg65_17
    rw [registerStep,fallPC,pc_add _ 65 66 _ rfl] at run
    exact run
  have r66 : BodyReplay base stop t66 [mark base 66] t67 := by
    have reg66_26 : t66.regs.get? .x26 = some l.workspace.base := by
      unfold t66 t65 t64 t63 t62
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact work
    have reg66_17 : t66.regs.get? .x17 = some 13240#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_registers (region _ k66 rfl) 66 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 11) l.workspace.base 13240#64 rfl reg66_26 reg66_17
    rw [registerStep,fallPC,pc_add _ 66 67 _ rfl] at run
    exact run
  have r67 : BodyReplay base stop t67 [mark base 67] (sendEndpoint l base s) :=
    call (region _ k67 rfl) 67 68 (read_put _ _ _) .endpoint (-7412) rfl rfl rfl aligned
      (region _ (kept_put k67 .nextPC _ rfl) rfl).compressed
  exact ⟨r61.append (r62.append (r63.append (r64.append (r65.append (r66.append r67))))),
    kept_put (kept_put (kept_put k67 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.NodesRecord.RISCV64
