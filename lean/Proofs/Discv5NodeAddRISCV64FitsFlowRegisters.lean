import Proofs.Discv5NodeAddRISCV64FitsFlow

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.SetEndpoint.RISCV64
  (regNumber decodeGPR numberedReg assignGPR assignGPR_other aligned_add decodeGPR_put_pc addi_form rtype_form)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem same_number {a b : regidx} (eq : regNumber a = regNumber b) : a = b := by
  cases a with
  | Regidx x =>
    cases b with
    | Regidx y => exact congrArg regidx.Regidx (BitVec.eq_of_toNat_eq eq)

private theorem reg_number_injective {a b : regidx}
    (nonzeroA : regNumber a ≠ 0) (nonzeroB : regNumber b ≠ 0) (same : numberedReg (regNumber a) = numberedReg (regNumber b)) : a = b := by
  cases a with
  | Regidx x =>
    cases b with
    | Regidx y =>
      have all : ∀ i j : Fin 32, i.val ≠ 0 → j.val ≠ 0 → numberedReg i.val = numberedReg j.val → i = j := by decide +kernel
      exact congrArg regidx.Regidx (BitVec.eq_of_toNat_eq (congrArg Fin.val (all x.toFin y.toFin nonzeroA nonzeroB same)))

theorem decodeGPR_put_PC (s : Machine) (r : regidx) (pc : Address) :
    decodeGPR (put s .PC pc) r = decodeGPR s r := by
  cases r with
  | Regidx n => split_gpr n <;> simp [decodeGPR,regNumber,numberedReg,read_put_other]

theorem decodeGPR_assign_other {s : Machine} {r dst : regidx} {value : Address}
    (apart : regNumber r ≠ regNumber dst) : decodeGPR (assignGPR s dst value) r = decodeGPR s r := by
  by_cases zeroR : regNumber r = 0
  · simp [decodeGPR,zeroR]
  by_cases zeroDst : regNumber dst = 0
  · simp [assignGPR,zeroDst]
  have distinct : numberedReg (regNumber r) ≠ numberedReg (regNumber dst) :=
    fun same => apart (congrArg regNumber (reg_number_injective zeroR zeroDst same))
  cases r with
  | Regidx n =>
    split_gpr n <;>
      simp only [decodeGPR,regNumber,numberedReg] at distinct ⊢ <;>
      first | rfl | exact assignGPR_other distinct

theorem decodeGPR_assign_same {s : Machine} {r : regidx} {value : Address} :
    decodeGPR (assignGPR s r value) r = some (if regNumber r = 0 then 0 else value) := by
  cases r with
  | Regidx n => split_gpr n <;> simp [assignGPR,decodeGPR,regNumber,numberedReg,read_put]

theorem decodeGPR_after_addi {s t : Machine} {src dst : regidx} {imm : BitVec 12}
    (srcAlign : ((decodeGPR s src).getD 0).toNat % 8 = 0)
    (immAlign : (imm.signExtend 64).toNat % 8 = 0)
    (effect : (execute_ITYPE imm src dst .ADDI).run s = .ok (.Retire_Success ()) t) :
    ((decodeGPR t dst).getD 0).toNat % 8 = 0 := by
  obtain ⟨value,known,rfl⟩ := addi_form effect
  rw [decodeGPR_assign_same]
  split
  · rfl
  · rw [known] at srcAlign
    exact aligned_add (by decide) srcAlign immAlign

theorem decodeGPR_after_add {s t : Machine} {a b dst : regidx}
    (alignA : ((decodeGPR s a).getD 0).toNat % 8 = 0)
    (alignB : ((decodeGPR s b).getD 0).toNat % 8 = 0)
    (effect : (execute_RTYPE b a dst .ADD).run s = .ok (.Retire_Success ()) t) :
    ((decodeGPR t dst).getD 0).toNat % 8 = 0 := by
  obtain ⟨x,y,knownA,knownB,rfl⟩ := rtype_form (.inl rfl) effect
  rw [decodeGPR_assign_same]
  split
  · rfl
  · rw [knownA] at alignA
    rw [knownB] at alignB
    exact aligned_add (by decide) alignA alignB

theorem decodeGPR_after_lui {s t : Machine} {dst : regidx} {imm : BitVec 20}
    (effect : (execute_UTYPE imm dst .LUI).run s = .ok (.Retire_Success ()) t) :
    ((decodeGPR t dst).getD 0).toNat % 8 = 0 := by
  simp [execute_UTYPE,run_bind,run_map,run_pure,Discv5.SetEndpoint.RISCV64.assignGPR_run,RETIRE_SUCCESS] at effect
  subst t
  rw [decodeGPR_assign_same]
  split
  · rfl
  · change ((imm ++ (0#12)).signExtend 64).toNat % 8 = 0
    have low : (((imm ++ (0#12)).signExtend 64).setWidth 3) = 0#3 := by bv_decide
    simpa only [BitVec.toNat_setWidth] using congrArg BitVec.toNat low

end Discv5.NodeAdd.RISCV64
