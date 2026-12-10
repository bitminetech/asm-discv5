import Proofs.Discv5SetEndpointRISCV64Retirement

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (patchRAM)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem put_patch (s : Machine) (reg : Register) (value : RegisterType reg) (peer : Address) (byte : BitVec 8) :
    put (patchRAM s peer byte) reg value = patchRAM (put s reg value) peer byte := rfl

theorem addi_patch {s t : Machine} {src dst : regidx} {imm : BitVec 12}
    (peer : Address) (byte : BitVec 8)
    (effect : (execute_ITYPE imm src dst .ADDI).run s = .ok (.Retire_Success ()) t) :
    (execute_ITYPE imm src dst .ADDI).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  obtain ⟨v,h,rfl⟩ := addi_form effect
  have same : decodeGPR (patchRAM s peer byte) src = some v := (decodeGPR_patch _ _ _ _).trans h
  simp [execute_ITYPE,run_bind,run_map,run_pure,read_gpr_known _ _ _ same,assignGPR_run,assignGPR_patch,RETIRE_SUCCESS]
  rfl

theorem rtype_patch {s t : Machine} {a b dst : regidx} {op : rop}
    (peer : Address) (byte : BitVec 8) (supported : op = .ADD ∨ op = .OR)
    (effect : (execute_RTYPE b a dst op).run s = .ok (.Retire_Success ()) t) :
    (execute_RTYPE b a dst op).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := rtype_form supported effect
  have ax : decodeGPR (patchRAM s peer byte) a = some x := (decodeGPR_patch _ _ _ _).trans hx
  have byy : decodeGPR (patchRAM s peer byte) b = some y := (decodeGPR_patch _ _ _ _).trans hy
  rcases supported with rfl | rfl <;>
    simp [execute_RTYPE,run_bind,run_map,run_pure,read_gpr_known _ _ _ ax,read_gpr_known _ _ _ byy,
      assignGPR_run,assignGPR_patch,RETIRE_SUCCESS,binaryValue]

theorem mul_patch {s t : Machine} {a b dst : regidx} {op : mul_op}
    (peer : Address) (byte : BitVec 8)
    (effect : (execute_MUL b a dst op).run s = .ok (.Retire_Success ()) t) :
    (execute_MUL b a dst op).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := mul_form effect
  have ax : decodeGPR (patchRAM s peer byte) a = some x := (decodeGPR_patch _ _ _ _).trans hx
  have byy : decodeGPR (patchRAM s peer byte) b = some y := (decodeGPR_patch _ _ _ _).trans hy
  simp [execute_MUL,run_bind,run_map,run_pure,read_gpr_known _ _ _ ax,read_gpr_known _ _ _ byy,
    assignGPR_run,assignGPR_patch,RETIRE_SUCCESS]

theorem auipc_patch {s t : Machine} {dst : regidx} {imm : BitVec 20} {pc : Address}
    (peer : Address) (byte : BitVec 8) (atPC : s.regs.get? .PC = some pc)
    (effect : (execute_UTYPE imm dst .AUIPC).run s = .ok (.Retire_Success ()) t) :
    (execute_UTYPE imm dst .AUIPC).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  rw [auipc_form atPC effect]
  have readPC : (readReg .PC).run (patchRAM s peer byte) = .ok pc (patchRAM s peer byte) :=
    run_read _ .PC pc atPC
  simp [execute_UTYPE,run_bind,run_map,run_pure,get_arch_pc,readPC,assignGPR_run,assignGPR_patch,RETIRE_SUCCESS]
  rfl

theorem jal_patch {s t : Machine} {dst : regidx} {imm : BitVec 21} {pc next : Address}
    (peer : Address) (byte : BitVec 8) (atPC : s.regs.get? .PC = some pc)
    (atNext : s.regs.get? .nextPC = some next)
    (align : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (patched : (currentlyEnabled .Ext_Zca).run (patchRAM s peer byte) = .ok true (patchRAM s peer byte))
    (effect : (execute_JAL imm dst).run s = .ok (.Retire_Success ()) t) :
    (execute_JAL imm dst).run (patchRAM s peer byte) = .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  rw [jal_form atPC atNext align zca effect]
  have readPC : (readReg .PC).run (patchRAM s peer byte) = .ok pc (patchRAM s peer byte) :=
    run_read _ .PC pc atPC
  have readNext : (get_next_pc ()).run (patchRAM s peer byte) = .ok next (patchRAM s peer byte) :=
    run_read _ .nextPC next atNext
  have jump := permit_jump _ _ align patched
  change (jump_to (pc + sign_extend (m := 64) imm)).run (patchRAM s peer byte) = _ at jump
  simp [execute_JAL,run_bind,run_map,run_pure,readPC,readNext,assignGPR_run,put_patch,assignGPR_patch,jump,RETIRE_SUCCESS]

theorem branch_patch {s t : Machine} {a b : regidx} {imm : BitVec 13} {op : bop} {pc : Address}
    (peer : Address) (byte : BitVec 8) (atPC : s.regs.get? .PC = some pc)
    (align : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (patched : (currentlyEnabled .Ext_Zca).run (patchRAM s peer byte) = .ok true (patchRAM s peer byte))
    (effect : (execute_BTYPE imm b a op).run s = .ok (.Retire_Success ()) t) :
    (execute_BTYPE imm b a op).run (patchRAM s peer byte) = .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := branch_form atPC align zca effect
  have ax : decodeGPR (patchRAM s peer byte) a = some x := (decodeGPR_patch _ _ _ _).trans hx
  have byy : decodeGPR (patchRAM s peer byte) b = some y := (decodeGPR_patch _ _ _ _).trans hy
  have readPC : (readReg .PC).run (patchRAM s peer byte) = .ok pc (patchRAM s peer byte) :=
    run_read _ .PC pc atPC
  have jump := permit_jump _ _ align patched
  change (jump_to (pc + sign_extend (m := 64) imm)).run (patchRAM s peer byte) = _ at jump
  cases op <;> simp only [execute_BTYPE,run_bind,run_pure,read_gpr_known _ _ _ ax,read_gpr_known _ _ _ byy,branchTaken] <;>
    split <;> simp [run_bind,readPC,jump,RETIRE_SUCCESS,run_pure,put_patch]

theorem jalr_patch {s t : Machine} {src dst : regidx} {imm : BitVec 12} {next : Address}
    (peer : Address) (byte : BitVec 8) (atNext : s.regs.get? .nextPC = some next)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (elp : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (patched : (currentlyEnabled .Ext_Zca).run (patchRAM s peer byte) = .ok true (patchRAM s peer byte))
    (patchedELP : (currentlyEnabled .Ext_Zicfilp).run (patchRAM s peer byte) = .ok false (patchRAM s peer byte))
    (effect : (execute_JALR imm src dst).run s = .ok (.Retire_Success ()) t) :
    (execute_JALR imm src dst).run (patchRAM s peer byte) = .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  obtain ⟨v,hv,rfl⟩ := jalr_form atNext zca elp effect
  have sv : decodeGPR (patchRAM s peer byte) src = some v := (decodeGPR_patch _ _ _ _).trans hv
  have readNext : (get_next_pc ()).run (patchRAM s peer byte) = .ok next (patchRAM s peer byte) :=
    run_read _ .nextPC next atNext
  have noELP : (update_elp_state src).run (patchRAM s peer byte) = .ok () (patchRAM s peer byte) := by
    simp [update_elp_state,run_bind,run_map,run_pure,patchedELP]
  have align : Sail.BitVec.access (Sail.BitVec.update (v + imm.signExtend 64) 0 0#1) 0 = 0#1 := by
    simp [Sail.BitVec.update,Sail.BitVec.access,Sail.BitVec.updateSubrange']
  have jump := permit_jump _ _ align patched
  change (jump_to (Sail.BitVec.update (v + sign_extend (m := 64) imm) 0 0#1)).run (patchRAM s peer byte) = _ at jump
  simp [execute_JALR,run_bind,run_map,run_pure,noELP,readNext,read_gpr_known _ _ _ sv,
    jump,assignGPR_run,put_patch,assignGPR_patch,RETIRE_SUCCESS]

end Discv5.SetEndpoint.RISCV64
