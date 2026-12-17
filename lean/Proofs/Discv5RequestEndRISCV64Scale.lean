import Proofs.Discv5RequestEndRISCV64Liveness

namespace Discv5.RequestEnd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def slotOffset (j : Fin 4) : Address := BitVec.ofNat 64 (1848*j.val)

theorem address_sum (root : Address) (j : Fin 4) :
    root + 238000 + slotOffset j = root + BitVec.ofNat 64 (238000+1848*j.val) := by
  rw [slotOffset,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

open Discv5.SetEndpoint.RISCV64 (read_gpr_known decodeGPR_put_pc assignGPR assignGPR_run)

def scaled (base : Address) (j : Fin 4) (s : Machine) :=
  let t := advanceData s (sitePC base 49) .x6 1848
  advanceData t (sitePC base 50) .x5 (slotOffset j)

private theorem scaled_index : ∀ j : Fin 4,
    mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2
      (BitVec.ofNat 64 j.val) 1848 lowProduct.result_part = slotOffset j := by
  decide +kernel

theorem scale_run {p : Placement} {s : Machine} {base stop : Address} {j : Fin 4}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 48)) (idx : s.regs.get? .x5 = some (BitVec.ofNat 64 j.val)) :
    BodyReplay base stop s [mark base 48,mark base 49] (scaled base j s) ∧ Kept s (scaled base j s) := by
  let t := advanceData s (sitePC base 49) .x6 1848
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 48] t := by
    have path := add_register_immediate (region _ (.refl s) rfl) 48 pc
      (.Regidx 0) (.Regidx 6) 1848 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 48 49 _ rfl] at path
    exact path
  let ready := put t .nextPC (fallPC base 49)
  have left : t.regs.get? .x5 = some (BitVec.ofNat 64 j.val) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans idx
  have right : t.regs.get? .x6 = some 1848 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have l : decodeGPR ready (.Regidx 5) = some (BitVec.ofNat 64 j.val) :=
    (decodeGPR_put_pc _ _ _).trans left
  have r : decodeGPR ready (.Regidx 6) = some 1848 := (decodeGPR_put_pc _ _ _).trans right
  have effect : (executeScalar (siteAt 49).scalar).run ready =
      .ok (.Retire_Success ()) (assignGPR ready (.Regidx 5) (slotOffset j)) := by
    change (execute_MUL (.Regidx 6) (.Regidx 5) (.Regidx 5) lowProduct).run ready = _
    simp only [execute_MUL,run_bind,run_pure,read_gpr_known _ _ _ l,read_gpr_known _ _ _ r]
    erw [scaled_index]
    rfl
  have run := retire_at (region t kt rfl) 49 (read_put _ _ _) effect
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  unfold ready at run
  rw [show fallPC base 49 = sitePC base 50 from pc_add _ 49 50 _ rfl] at run
  exact ⟨first.append run,advance_kept kt _ _ _ rfl⟩

theorem locate_run {p : Placement} {s : Machine} {base stop root : Address} {j : Fin 4}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 54))
    (ptr : s.regs.get? .x6 = some (root+238000)) (idx : s.regs.get? .x5 = some (slotOffset j)) :
    BodyReplay base stop s [mark base 54]
      (advanceData s (sitePC base 55) .x20 (root + BitVec.ofNat 64 (238000+1848*j.val))) := by
  have path := add_registers entry 54 pc (.Regidx 5) (.Regidx 6) (.Regidx 20)
      (root+238000) (slotOffset j) rfl ptr idx
  rw [registerStep,fallPC,pc_add _ 54 55 _ rfl,address_sum] at path
  exact path
end Discv5.RequestEnd.RISCV64
