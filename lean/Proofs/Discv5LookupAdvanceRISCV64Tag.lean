import Proofs.Discv5LookupAdvanceRISCV64Finish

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


def packedTag (slot : Address) : Address := (slot <<< 16) ||| 259


open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.SetEndpoint.RISCV64 (read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_run assignGPR_nextPC)

def tagged (base slot v10 v11 : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 55) .x13 v11
  let u := advanceData t (sitePC base 56) .x14 v10
  let v := advanceData u (sitePC base 57) .x12 (slot <<< 16)
  advanceData v (sitePC base 58) .x12 (packedTag slot)

def tagTrace (base : Address) := [mark base 54,mark base 55,mark base 56,mark base 57]

theorem tag_run {p : Placement} {s : Machine} {base stop slot v10 v11 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 54))
    (arg : s.regs.get? .x10 = some v10) (arg' : s.regs.get? .x11 = some v11)
    (tag : s.regs.get? .x22 = some slot) :
    BodyReplay base stop s (tagTrace base) (tagged base slot v10 v11 s) ∧
      Kept s (tagged base slot v10 v11 s) := by
  let t := advanceData s (sitePC base 55) .x13 v11
  let u := advanceData t (sitePC base 56) .x14 v10
  let v := advanceData u (sitePC base 57) .x12 (slot <<< 16)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have a : BodyReplay base stop s [mark base 54] t := by
    have run := move_register (region _ (.refl s) rfl) 54 pc
      (.Regidx 11) (.Regidx 13) v11 rfl arg'
    rw [registerStep,fallPC,pc_add _ 54 55 _ rfl] at run
    exact run
  have b : BodyReplay base stop t [mark base 55] u := by
    have src : t.regs.get? .x10 = some v10 :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
    have run := move_register (region _ kt rfl) 55 (read_put _ _ _)
      (.Regidx 10) (.Regidx 14) v10 rfl src
    rw [registerStep,fallPC,pc_add _ 55 56 _ rfl] at run
    exact run
  have c : BodyReplay base stop u [mark base 56] v := by
    have src : u.regs.get? .x22 = some slot := by
      unfold u t
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
        advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact tag
    let ready := put u .nextPC (fallPC base 56)
    have read := read_gpr_known ready (.Regidx 22) slot ((decodeGPR_put_pc _ _ _).trans src)
    have effect : (executeScalar (siteAt 56).scalar).run ready =
        .ok (.Retire_Success ()) (put ready .x12 (slot <<< 16)) := by
      change (execute_SHIFTIOP 16 (.Regidx 22) (.Regidx 12) .SLLI).run ready = _
      simp only [execute_SHIFTIOP,run_bind,read,run_pure]
      rfl
    have path := retire_at (region _ ku rfl) 56 (read_put _ _ _) effect
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    unfold ready fallPC at path
    rw [pc_add _ 56 57 _ rfl] at path
    exact path
  have d : BodyReplay base stop v [mark base 57] (tagged base slot v10 v11 s) := by
    have src : v.regs.get? .x12 = some (slot <<< 16) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    let ready := put v .nextPC (fallPC base 57)
    have read := read_gpr_known ready (.Regidx 12) _ ((decodeGPR_put_pc _ _ _).trans src)
    have effect : (executeScalar (siteAt 57).scalar).run ready =
        .ok (.Retire_Success ()) (put ready .x12 (packedTag slot)) := by
      change (execute_ITYPE 259 (.Regidx 12) (.Regidx 12) .ORI).run ready = _
      simp only [execute_ITYPE,run_bind,read,run_pure]
      rfl
    have path := retire_at (region _ kv rfl) 57 (read_put _ _ _) effect
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    unfold ready fallPC at path
    rw [pc_add _ 57 58 _ rfl] at path
    exact path
  exact ⟨a.append (b.append (c.append d)),advance_kept kv _ _ _ rfl⟩

end Discv5.LookupAdvance.RISCV64
