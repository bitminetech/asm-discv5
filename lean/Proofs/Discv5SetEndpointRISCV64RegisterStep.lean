import Proofs.Discv5SetEndpointRISCV64Registers

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (patchRAM)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem read_gpr_known (s : Machine) (idx : regidx) (v : Address)
    (known : decodeGPR s idx = some v) : (rX_bits idx).run s = .ok v s := by
  rw [decodeGPR_run,known]

theorem read_gpr_missing (s : Machine) (idx : regidx)
    (missing : decodeGPR s idx = none) : (rX_bits idx).run s = .error .Unreachable s := by
  rw [decodeGPR_run,missing]
  rfl

theorem decodeGPR_put_pc (s : Machine) (idx : regidx) (pc : Address) :
    decodeGPR (put s .nextPC pc) idx = decodeGPR s idx := by
  cases idx with
  | Regidx n => split_gpr n <;>
    simp [decodeGPR,regNumber,numberedReg,read_put_other]

theorem assignGPR_nextPC (s : Machine) (idx : regidx) (value : Address) :
    (assignGPR s idx value).regs.get? .nextPC = s.regs.get? .nextPC := by
  cases idx with
  | Regidx n => split_gpr n <;> simp [assignGPR,regNumber,numberedReg,read_put_other]

theorem addi_form {s t : Machine} {src dst : regidx} {imm : BitVec 12}
    (effect : (execute_ITYPE imm src dst .ADDI).run s = .ok (.Retire_Success ()) t) :
    ∃ v, decodeGPR s src = some v ∧ t = assignGPR s dst (v + imm.signExtend 64) := by
  cases h : decodeGPR s src with
  | none =>
    simp [execute_ITYPE,run_bind,read_gpr_missing _ _ h] at effect
  | some v =>
    refine ⟨v,rfl,?_⟩
    simp [execute_ITYPE,run_bind,run_map,run_pure,read_gpr_known _ _ _ h,assignGPR_run,RETIRE_SUCCESS] at effect
    exact effect.symm

def binaryValue (op : rop) (left right : Address) : Address :=
  match op with
  | .ADD => left + right
  | .OR => left ||| right
  | _ => 0

theorem rtype_form {s t : Machine} {a b dst : regidx} {op : rop}
    (supported : op = .ADD ∨ op = .OR)
    (effect : (execute_RTYPE b a dst op).run s = .ok (.Retire_Success ()) t) :
    ∃ left right, decodeGPR s a = some left ∧ decodeGPR s b = some right ∧
      t = assignGPR s dst (binaryValue op left right) := by
  rcases supported with rfl | rfl <;>
    cases hA : decodeGPR s a <;> cases hB : decodeGPR s b <;>
    simp_all [execute_RTYPE,run_bind,run_map,run_pure,read_gpr_missing,read_gpr_known,assignGPR_run,
      RETIRE_SUCCESS,binaryValue]

theorem mul_form {s t : Machine} {a b dst : regidx} {op : mul_op}
    (effect : (execute_MUL b a dst op).run s = .ok (.Retire_Success ()) t) :
    ∃ left right, decodeGPR s a = some left ∧ decodeGPR s b = some right ∧
      t = assignGPR s dst (mult_to_bits_half (l := LeanRV64D.Functions.xlen) op.signed_rs1 op.signed_rs2 left right op.result_part) := by
  cases hA : decodeGPR s a <;> cases hB : decodeGPR s b <;>
    simp_all [execute_MUL,run_bind,run_map,run_pure,read_gpr_missing,read_gpr_known,assignGPR_run,RETIRE_SUCCESS]

theorem auipc_form {s t : Machine} {dst : regidx} {imm : BitVec 20} {pc : Address}
    (atPC : s.regs.get? .PC = some pc)
    (effect : (execute_UTYPE imm dst .AUIPC).run s = .ok (.Retire_Success ()) t) :
    t = assignGPR s dst (pc + (imm ++ 0#12).signExtend 64) := by
  have readPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp [execute_UTYPE,run_bind,run_map,run_pure,readPC,assignGPR_run,RETIRE_SUCCESS] at effect
  exact effect.symm

theorem jal_form {s t : Machine} {dst : regidx} {imm : BitVec 21} {pc next : Address}
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (align : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (effect : (execute_JAL imm dst).run s = .ok (.Retire_Success ()) t) :
    t = assignGPR (put s .nextPC (pc + imm.signExtend 64)) dst next := by
  have linkRead : (get_next_pc ()).run s = .ok next s := run_read _ _ _ atNext
  have jump := permit_jump s _ align zca
  change (jump_to (pc + sign_extend (m := 64) imm)).run s = _ at jump
  simp [execute_JAL,run_bind,run_map,run_pure,linkRead,run_read s .PC pc atPC,assignGPR_run,jump,RETIRE_SUCCESS] at effect
  exact effect.symm

def branchTaken (op : bop) (a b : Address) : Bool :=
  match op with
  | .BEQ => a == b | .BNE => a != b
  | .BLT => zopz0zI_s a b | .BGE => zopz0zKzJ_s a b
  | .BLTU => zopz0zI_u a b | .BGEU => zopz0zKzJ_u a b

theorem branch_form {s t : Machine} {a b : regidx} {imm : BitVec 13} {op : bop} {pc : Address}
    (atPC : s.regs.get? .PC = some pc)
    (align : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (effect : (execute_BTYPE imm b a op).run s = .ok (.Retire_Success ()) t) :
    ∃ left right, decodeGPR s a = some left ∧ decodeGPR s b = some right ∧
      t = if branchTaken op left right then put s .nextPC (pc + imm.signExtend 64) else s := by
  have jump := permit_jump s _ align zca
  change (jump_to (pc + sign_extend (m := 64) imm)).run s = _ at jump
  cases hA : decodeGPR s a <;> cases hB : decodeGPR s b <;> cases op <;>
    simp_all [execute_BTYPE,run_bind,run_map,run_pure,read_gpr_missing,read_gpr_known,
      run_read s .PC pc atPC,RETIRE_SUCCESS,branchTaken] <;> split at effect <;> simp_all [run_read s .PC pc atPC,run_bind,run_map,run_pure]

theorem jalr_form {s t : Machine} {src dst : regidx} {imm : BitVec 12} {next : Address}
    (atNext : s.regs.get? .nextPC = some next)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (elp : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (effect : (execute_JALR imm src dst).run s = .ok (.Retire_Success ()) t) :
    ∃ v, decodeGPR s src = some v ∧
      t = assignGPR (put s .nextPC (Sail.BitVec.update (v + imm.signExtend 64) 0 0#1)) dst next := by
  have linkRead : (get_next_pc ()).run s = .ok next s := run_read _ _ _ atNext
  have noELP : (update_elp_state src).run s = .ok () s := by
    simp [update_elp_state,run_bind,run_map,run_pure,elp]
  cases h : decodeGPR s src with
  | none => simp [execute_JALR,run_bind,run_map,run_pure,noELP,linkRead,read_gpr_missing _ _ h] at effect
  | some v =>
    refine ⟨v,rfl,?_⟩
    have align : Sail.BitVec.access (Sail.BitVec.update (v + imm.signExtend 64) 0 0#1) 0 = 0#1 := by
      simp [Sail.BitVec.update,Sail.BitVec.access,Sail.BitVec.updateSubrange']
    have jump := permit_jump s _ align zca
    change (jump_to (Sail.BitVec.update (v + sign_extend (m := 64) imm) 0 0#1)).run s = _ at jump
    simp [execute_JALR,run_bind,run_map,run_pure,noELP,linkRead,read_gpr_known _ _ _ h,
      jump,assignGPR_run,RETIRE_SUCCESS] at effect
    exact effect.symm

end Discv5.SetEndpoint.RISCV64
