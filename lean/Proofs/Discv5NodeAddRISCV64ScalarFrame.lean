import Proofs.Discv5NodeAddRISCV64Register

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SetEndpoint.RISCV64
  (assignGPR decodeGPR read_gpr_known read_gpr_missing assignGPR_run)

set_option linter.unusedSimpArgs false

theorem immediate_form {s t : Machine} {src dst : regidx} {imm : BitVec 12} {op : iop}
    (effect : (execute_ITYPE imm src dst op).run s = .ok (.Retire_Success ()) t) :
    ∃ value, t = assignGPR s dst value := by
  cases read : decodeGPR s src with
  | none =>
    cases op <;> simp [execute_ITYPE,run_bind,read_gpr_missing _ _ read] at effect
  | some value =>
    cases op <;>
      simp [execute_ITYPE,run_bind,run_map,run_pure,read_gpr_known _ _ _ read,
        assignGPR_run,RETIRE_SUCCESS] at effect <;>
      exact ⟨_,effect.symm⟩

theorem register_binary_form {s t : Machine} {a b dst : regidx} {op : rop}
    (effect : (execute_RTYPE b a dst op).run s = .ok (.Retire_Success ()) t) :
    ∃ value, t = assignGPR s dst value := by
  cases left : decodeGPR s a with
  | none =>
    cases op <;> simp [execute_RTYPE,run_bind,read_gpr_missing _ _ left] at effect
  | some x =>
    cases right : decodeGPR s b with
    | none =>
      cases op <;>
        simp [execute_RTYPE,run_bind,read_gpr_known _ _ _ left,read_gpr_missing _ _ right] at effect
    | some y =>
      cases op <;>
        simp [execute_RTYPE,run_bind,run_map,run_pure,read_gpr_known _ _ _ left,
          read_gpr_known _ _ _ right,assignGPR_run,RETIRE_SUCCESS] at effect <;>
        exact ⟨_,effect.symm⟩

theorem shift_immediate_form {s t : Machine} {src dst : regidx} {shift : BitVec 6} {op : sop}
    (effect : (execute_SHIFTIOP shift src dst op).run s = .ok (.Retire_Success ()) t) :
    ∃ value, t = assignGPR s dst value := by
  cases read : decodeGPR s src with
  | none =>
    cases op <;> simp [execute_SHIFTIOP,run_bind,read_gpr_missing _ _ read] at effect
  | some value =>
    cases op <;>
      simp [execute_SHIFTIOP,run_bind,run_map,run_pure,read_gpr_known _ _ _ read,
        assignGPR_run,RETIRE_SUCCESS] at effect <;>
      exact ⟨_,effect.symm⟩

theorem lui_form {s t : Machine} {dst : regidx} {imm : BitVec 20}
    (effect : (execute_UTYPE imm dst .LUI).run s = .ok (.Retire_Success ()) t) :
    ∃ value, t = assignGPR s dst value := by
  simp [execute_UTYPE,run_bind,run_map,run_pure,assignGPR_run,RETIRE_SUCCESS] at effect
  exact ⟨_,effect.symm⟩

end Discv5.NodeAdd.RISCV64
