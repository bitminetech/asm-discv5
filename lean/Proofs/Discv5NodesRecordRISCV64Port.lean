import Proofs.Discv5NodesRecordRISCV64Gate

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


def portTarget (port : Address) : SiteIndex := if 1024 < port.toNat then 75 else 133

def portTrace (base work : Address) :=
  [mark base 69,
   mark base 70,
   mark base 71,
   observe (sitePC base 72) (siteAt 72) ((work+13240#64)+0#64),
   mark base 73,mark base 74]

def portState (s : Machine) (base work port : Address) :=
  let t70 := advanceData s (sitePC base 70) .x17 12288#64
  let t71 := advanceData t70 (sitePC base 71) .x17 13240#64
  let t72 := advanceData t71 (sitePC base 72) .x5 (work+13240#64)
  let t73 := advanceData t72 (sitePC base 73) .x5 port
  let t74 := advanceData t73 (sitePC base 74) .x17 1024#64
  branchState t74 (sitePC base (portTarget port))

theorem port_run {p : Placement} {s : Machine} {base stop work port : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 69)) (workspace : s.regs.get? .x26 = some work)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((work+13240#64)+0#64))
    (data : mappedBytes (view p s) ((work+13240#64)+0#64) 8 = port) :
    BodyReplay base stop s (portTrace base work) (portState s base work port) ∧
    Kept s (portState s base work port) ∧
    (portState s base work port).regs.get? .PC = some (sitePC base (portTarget port)) := by
  let t70 := advanceData s (sitePC base 70) .x17 12288#64
  let t71 := advanceData t70 (sitePC base 71) .x17 13240#64
  let t72 := advanceData t71 (sitePC base 72) .x5 (work+13240#64)
  let t73 := advanceData t72 (sitePC base 73) .x5 port
  let t74 := advanceData t73 (sitePC base 74) .x17 1024#64
  have k70 : Kept s t70 := advance_kept (.refl s) _ _ _ rfl
  have k71 : Kept s t71 := advance_kept k70 _ _ _ rfl
  have k72 : Kept s t72 := advance_kept k71 _ _ _ rfl
  have k73 : Kept s t73 := advance_kept k72 _ _ _ rfl
  have k74 : Kept s t74 := advance_kept k73 _ _ _ rfl
  have addr72 : t72.regs.get? .x5 = some (work+13240#64) := advance_value _ _ _ _ (by decide)
  have r69 : BodyReplay base stop s [mark base 69] t70 := by
    let z := put (put s .nextPC (fallPC base 69)) .x17 12288#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 69).scalar).run
        (put s .nextPC (fallPC base 69)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 69) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (region _ (.refl s) rfl) 69 pc eff next
    unfold z at run
    rw [fallPC,pc_add _ 69 70 _ rfl] at run
    exact run
  have r70 : BodyReplay base stop t70 [mark base 70] t71 := by
    have reg70_17 : t70.regs.get? .x17 = some 12288#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ k70 rfl) 70 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) 952 12288#64 rfl reg70_17
    rw [registerStep,fallPC,pc_add _ 70 71 _ rfl] at run
    exact run
  have r71 : BodyReplay base stop t71 [mark base 71] t72 := by
    have reg71_26 : t71.regs.get? .x26 = some work := by
      unfold t71 t70
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact workspace
    have reg71_17 : t71.regs.get? .x17 = some 13240#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_registers (region _ k71 rfl) 71 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 5) work 13240#64 rfl reg71_26 reg71_17
    rw [registerStep,fallPC,pc_add _ 71 72 _ rfl] at run
    exact run
  have r72 : BodyReplay base stop t72 [observe (sitePC base 72) (siteAt 72) ((work+13240#64)+0#64)] t73 := by
    have run := load_dword (region _ k72 rfl) 72 (read_put _ _ _) (.Regidx 5) (.Regidx 5) 0 (work+13240#64) rfl addr72 (grant _ (kept_put k72 .nextPC _ rfl) rfl)
    have load : mappedBytes (view p t72) ((work+13240#64)+(0 : BitVec 12).signExtend 64) 8 = port := data
    have addr : effectiveAddress t72 (siteAt 72) = (work+13240#64)+0#64 := by
      change (t72.regs.get? .x5).getD 0 + (0 : BitVec 12).signExtend 64 = _
      rw [addr72]; rfl
    dsimp only at run
    rw [observed,addr,load] at run
    rw [registerStep,fallPC,pc_add _ 72 73 _ rfl] at run
    exact run
  have r73 : BodyReplay base stop t73 [mark base 73] t74 := by
    have run := add_register_immediate (region _ k73 rfl) 73 (read_put _ _ _)
      (.Regidx 0) (.Regidx 17) 1024 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 73 74 _ rfl] at run
    exact run
  have r74 : BodyReplay base stop t74 [mark base 74] (portState s base work port) := by
    have left : t74.regs.get? .x17 = some 1024#64 := advance_value _ _ _ _ (by decide)
    have right : t74.regs.get? .x5 = some port := by
      unfold t74
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact advance_value _ _ _ _ (by decide)
    have edge : sitePC base 74 + (192 : BitVec 13).signExtend 64 = sitePC base 133 :=
      pc_add base 74 133 _ rfl
    have fall : fallPC base 74 = sitePC base 75 := pc_add base 74 75 _ rfl
    have next := region _ (kept_put k74 .nextPC (fallPC base 74) rfl) rfl
    have run := branch_register (region t74 k74 rfl) 74 (read_put _ _ _) next.compressed
      (.Regidx 17) (.Regidx 5) 192 .BGEU rfl 1024#64 port left right
      (by rw [edge]; exact site_even next 133)
    have test : branchTaken .BGEU 1024#64 port = !decide (1024 < port.toNat) := by
      apply Bool.eq_iff_iff.mpr
      simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
      omega
    dsimp only at run
    rw [test,edge,fall] at run
    unfold portState portTarget
    by_cases high : 1024 < port.toNat
    · rw [if_pos high]
      rw [if_neg (by simp [high])] at run
      exact run
    · rw [if_neg high]
      rw [if_pos (by simp [high])] at run
      exact run
  exact ⟨r69.append (r70.append (r71.append (r72.append ((r73.append r74))))),
    kept_put (kept_put k74 .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩

end Discv5.NodesRecord.RISCV64
