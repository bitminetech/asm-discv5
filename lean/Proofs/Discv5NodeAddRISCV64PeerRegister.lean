import Proofs.Discv5SetEndpointRISCV64RegisterPeer

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SetEndpoint.RISCV64
  (decodeGPR decodeGPR_patch read_gpr_known read_gpr_missing assignGPR_run assignGPR_patch)

set_option linter.unusedSimpArgs false

theorem immediate_patch {s t : Machine} {src dst : regidx} {imm : BitVec 12} {op : iop}
    (peer : Address) (byte : BitVec 8)
    (effect : (execute_ITYPE imm src dst op).run s = .ok (.Retire_Success ()) t) :
    (execute_ITYPE imm src dst op).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  cases read : decodeGPR s src with
  | none =>
    cases op <;> simp [execute_ITYPE,run_bind,read_gpr_missing _ _ read] at effect
  | some value =>
    have patched := (decodeGPR_patch s src peer byte).trans read
    cases op <;>
      simp [execute_ITYPE,run_bind,run_map,run_pure,read_gpr_known _ _ _ read,
        assignGPR_run,RETIRE_SUCCESS] at effect <;>
      simp [execute_ITYPE,run_bind,run_map,run_pure,read_gpr_known _ _ _ patched,
        assignGPR_run,assignGPR_patch,RETIRE_SUCCESS,effect]

theorem register_binary_patch {s t : Machine} {a b dst : regidx} {op : rop}
    (peer : Address) (byte : BitVec 8)
    (effect : (execute_RTYPE b a dst op).run s = .ok (.Retire_Success ()) t) :
    (execute_RTYPE b a dst op).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  cases left : decodeGPR s a with
  | none =>
    cases op <;> simp [execute_RTYPE,run_bind,read_gpr_missing _ _ left] at effect
  | some x =>
    cases right : decodeGPR s b with
    | none =>
      cases op <;>
        simp [execute_RTYPE,run_bind,read_gpr_known _ _ _ left,read_gpr_missing _ _ right] at effect
    | some y =>
      have patchedLeft := (decodeGPR_patch s a peer byte).trans left
      have patchedRight := (decodeGPR_patch s b peer byte).trans right
      cases op <;>
        simp [execute_RTYPE,run_bind,run_map,run_pure,read_gpr_known _ _ _ left,
          read_gpr_known _ _ _ right,assignGPR_run,RETIRE_SUCCESS] at effect <;>
        simp [execute_RTYPE,run_bind,run_map,run_pure,read_gpr_known _ _ _ patchedLeft,
          read_gpr_known _ _ _ patchedRight,assignGPR_run,assignGPR_patch,RETIRE_SUCCESS,effect]

theorem shift_immediate_patch {s t : Machine} {src dst : regidx} {shift : BitVec 6} {op : sop}
    (peer : Address) (byte : BitVec 8)
    (effect : (execute_SHIFTIOP shift src dst op).run s = .ok (.Retire_Success ()) t) :
    (execute_SHIFTIOP shift src dst op).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  cases read : decodeGPR s src with
  | none =>
    cases op <;> simp [execute_SHIFTIOP,run_bind,read_gpr_missing _ _ read] at effect
  | some value =>
    have patched := (decodeGPR_patch s src peer byte).trans read
    cases op <;>
      simp [execute_SHIFTIOP,run_bind,run_map,run_pure,read_gpr_known _ _ _ read,
        assignGPR_run,RETIRE_SUCCESS] at effect <;>
      simp [execute_SHIFTIOP,run_bind,run_map,run_pure,read_gpr_known _ _ _ patched,
        assignGPR_run,assignGPR_patch,RETIRE_SUCCESS,effect]

theorem lui_patch {s t : Machine} {dst : regidx} {imm : BitVec 20}
    (peer : Address) (byte : BitVec 8)
    (effect : (execute_UTYPE imm dst .LUI).run s = .ok (.Retire_Success ()) t) :
    (execute_UTYPE imm dst .LUI).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  simp [execute_UTYPE,run_bind,run_map,run_pure,assignGPR_run,RETIRE_SUCCESS] at effect
  simp [execute_UTYPE,run_bind,run_map,run_pure,assignGPR_run,assignGPR_patch,RETIRE_SUCCESS,effect]

end Discv5.NodeAdd.RISCV64
