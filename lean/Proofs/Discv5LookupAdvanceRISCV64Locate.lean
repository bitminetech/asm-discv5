import Proofs.Discv5LookupAdvanceRISCV64Count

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



open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.SetEndpoint.RISCV64 (read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_run assignGPR_nextPC)

theorem product (i : Fin 16) :
    mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 i.val)
      112#64 lowProduct.result_part = BitVec.ofNat 64 (i.val * 112) := by
  exact (show ∀ j : Fin 16,
      mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 j.val)
        112#64 lowProduct.result_part = BitVec.ofNat 64 (j.val * 112) by decide +kernel) i

def probe (base q : Address) (v : Fin 16) (s : Machine) :=
  let t := advanceData s (sitePC base 30) .x17 112
  let u := advanceData t (sitePC base 31) .x20 (BitVec.ofNat 64 (v.val*112))
  let w := advanceData u (sitePC base 32) .x20 (BitVec.ofNat 64 (v.val*112)+q)
  advanceData w (sitePC base 33) .x20 (BitVec.ofNat 64 (v.val*112)+q+56)

def probeTrace (base : Address) := [mark base 29,mark base 30,mark base 31,mark base 32]

theorem probe_run {p : Placement} {s : Machine} {base stop q : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 29)) (v : Fin 16)
    (look : s.regs.get? .x9 = some q) (idx : s.regs.get? .x19 = some (BitVec.ofNat 64 v.val)) :
    BodyReplay base stop s (probeTrace base) (probe base q v s) ∧
      Kept s (probe base q v s) := by
  let scaled := BitVec.ofNat 64 (v.val*112)
  let t := advanceData s (sitePC base 30) .x17 112
  let u := advanceData t (sitePC base 31) .x20 scaled
  let w := advanceData u (sitePC base 32) .x20 (scaled+q)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have kw : Kept s w := advance_kept ku _ _ _ rfl
  have a : BodyReplay base stop s [mark base 29] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 29 pc
      (.Regidx 0) (.Regidx 17) 112 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 29 30 _ rfl] at run
    exact run
  have b : BodyReplay base stop t [mark base 30] u := by
    let start := put t .nextPC (fallPC base 30)
    let out := assignGPR start (.Regidx 20) scaled
    have lt : t.regs.get? .x19 = some (BitVec.ofNat 64 v.val) :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans idx
    have rt : t.regs.get? .x17 = some 112#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have left := read_gpr_known start (.Regidx 19) _ ((decodeGPR_put_pc _ _ _).trans lt)
    have right := read_gpr_known start (.Regidx 17) _ ((decodeGPR_put_pc _ _ _).trans rt)
    have run : (executeScalar (siteAt 30).scalar).run start = .ok (.Retire_Success ()) out := by
      change (execute_MUL (.Regidx 17) (.Regidx 19) (.Regidx 20) lowProduct).run start = _
      simp only [execute_MUL,run_bind,left,right,run_pure]
      erw [product v]
      rw [assignGPR_run]
      rfl
    have path := retire_at (region t kt rfl) 30 (read_put _ _ _) run
      ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))
    unfold out start fallPC at path
    rw [pc_add _ 30 31 _ rfl] at path
    exact path
  have c : BodyReplay base stop u [mark base 31] w := by
    have left : u.regs.get? .x20 = some scaled :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have right : u.regs.get? .x9 = some q := by
      unfold u t
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
        advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact look
    have path := add_registers (region _ ku rfl) 31 (read_put _ _ _) (.Regidx 9) (.Regidx 20)
      (.Regidx 20) scaled q rfl left right
    rw [registerStep,fallPC,pc_add _ 31 32 _ rfl] at path
    exact path
  have d : BodyReplay base stop w [mark base 32] (probe base q v s) := by
    have src : w.regs.get? .x20 = some (scaled+q) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have path := add_register_immediate (region _ kw rfl) 32 (read_put _ _ _)
      (.Regidx 20) (.Regidx 20) 56 (scaled+q) rfl src
    rw [registerStep,fallPC,pc_add _ 32 33 _ rfl] at path
    exact path
  exact ⟨a.append (b.append (c.append d)),advance_kept kw _ _ _ rfl⟩

def seek (base q : Address) (v : Fin 16) (s : Machine) :=
  let t := advanceData s (sitePC base 44) .x17 112
  let u := advanceData t (sitePC base 45) .x20 (BitVec.ofNat 64 (v.val*112))
  let w := advanceData u (sitePC base 46) .x20 (BitVec.ofNat 64 (v.val*112)+q)
  advanceData w (sitePC base 47) .x20 (BitVec.ofNat 64 (v.val*112)+q+56)

def seekTrace (base : Address) := [mark base 43,mark base 44,mark base 45,mark base 46]

theorem seek_run {p : Placement} {s : Machine} {base stop q : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 43)) (v : Fin 16)
    (look : s.regs.get? .x9 = some q) (idx : s.regs.get? .x19 = some (BitVec.ofNat 64 v.val)) :
    BodyReplay base stop s (seekTrace base) (seek base q v s) ∧
      Kept s (seek base q v s) := by
  let scaled := BitVec.ofNat 64 (v.val*112)
  let t := advanceData s (sitePC base 44) .x17 112
  let u := advanceData t (sitePC base 45) .x20 scaled
  let w := advanceData u (sitePC base 46) .x20 (scaled+q)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have kw : Kept s w := advance_kept ku _ _ _ rfl
  have a : BodyReplay base stop s [mark base 43] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 43 pc
      (.Regidx 0) (.Regidx 17) 112 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 43 44 _ rfl] at run
    exact run
  have b : BodyReplay base stop t [mark base 44] u := by
    let start := put t .nextPC (fallPC base 44)
    let out := assignGPR start (.Regidx 20) scaled
    have lt : t.regs.get? .x19 = some (BitVec.ofNat 64 v.val) :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans idx
    have rt : t.regs.get? .x17 = some 112#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have left := read_gpr_known start (.Regidx 19) _ ((decodeGPR_put_pc _ _ _).trans lt)
    have right := read_gpr_known start (.Regidx 17) _ ((decodeGPR_put_pc _ _ _).trans rt)
    have run : (executeScalar (siteAt 44).scalar).run start = .ok (.Retire_Success ()) out := by
      change (execute_MUL (.Regidx 17) (.Regidx 19) (.Regidx 20) lowProduct).run start = _
      simp only [execute_MUL,run_bind,left,right,run_pure]
      erw [product v]
      rw [assignGPR_run]
      rfl
    have path := retire_at (region t kt rfl) 44 (read_put _ _ _) run
      ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))
    unfold out start fallPC at path
    rw [pc_add _ 44 45 _ rfl] at path
    exact path
  have c : BodyReplay base stop u [mark base 45] w := by
    have left : u.regs.get? .x20 = some scaled :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have right : u.regs.get? .x9 = some q := by
      unfold u t
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
        advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact look
    have path := add_registers (region _ ku rfl) 45 (read_put _ _ _) (.Regidx 9) (.Regidx 20)
      (.Regidx 20) scaled q rfl left right
    rw [registerStep,fallPC,pc_add _ 45 46 _ rfl] at path
    exact path
  have d : BodyReplay base stop w [mark base 46] (seek base q v s) := by
    have src : w.regs.get? .x20 = some (scaled+q) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have path := add_register_immediate (region _ kw rfl) 46 (read_put _ _ _)
      (.Regidx 20) (.Regidx 20) 56 (scaled+q) rfl src
    rw [registerStep,fallPC,pc_add _ 46 47 _ rfl] at path
    exact path
  exact ⟨a.append (b.append (c.append d)),advance_kept kw _ _ _ rfl⟩

end Discv5.LookupAdvance.RISCV64
