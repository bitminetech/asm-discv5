import Proofs.Discv5OnNodesRISCV64Pieces

namespace Discv5.OnNodes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite)
open Discv5.SetEndpoint.RISCV64 (mapped_store_byte decodeGPR_put_pc)
open Discv5.StoreBE.RISCV64 (patchRAM)

def stored8 (p : Placement) (base : Address) (i : SiteIndex) (s : Machine) (addr value : Address) :=
  put (patchRAM (put s .nextPC (fallPC base i)) (p.physical addr) (value.setWidth 8)) .PC (fallPC base i)

theorem store8 {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (slot value : Address)
    (op : (siteAt i).scalar = .STORE (imm, src, dst, 1))
    (based : decodeGPR s dst = some slot) (loaded : decodeGPR s src = some value)
    (grant : OrdinaryWrite (put s .nextPC (fallPC base i)) (slot + imm.signExtend 64)
      (p.physical (slot + imm.signExtend 64)) 1) :
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)]
      (stored8 p base i s (slot + imm.signExtend 64) value) := by
  let ready := put s .nextPC (fallPC base i)
  let patched := patchRAM ready (p.physical (slot + imm.signExtend 64)) (value.setWidth 8)
  have loc : decodeGPR ready dst = some slot := (decodeGPR_put_pc _ _ _).trans based
  have data : decodeGPR ready src = some value := (decodeGPR_put_pc _ _ _).trans loaded
  have effect : (executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) patched := by
    rw [op]
    change (execute_STORE imm src dst 1).run ready = _
    exact mapped_store_byte src dst imm (Discv5.NodeAdd.RISCV64.byte_write grant) loc data rfl
  have next : patched.regs.get? .nextPC = some (fallPC base i) := read_put _ _ _
  exact retire_at entry i atPC effect next

open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_nextPC assignGPR_run load_word_result word_vmem_from_RAM branchTaken)


theorem shift_left_5 {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (value : Address)
    (op : (siteAt i).scalar = .SHIFTIOP (5, src, dst, .SLLI))
    (known : decodeGPR t src = some value) :
    BodyReplay base stop t [observed t (sitePC base i) (siteAt i)]
      (registerStep base i t dst (value <<< 5)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst (value <<< 5)
  have input : decodeGPR prepared src = some value :=
    (decodeGPR_put_pc _ _ _).trans known
  have run : (executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_SHIFTIOP 5 src dst .SLLI).run prepared = _
    have read := read_gpr_known _ _ _ input
    simp only [execute_SHIFTIOP,run_bind,read,run_pure]
    rw [assignGPR_run]
    rfl
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

theorem shift_right_five {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (value : Address)
    (op : (siteAt i).scalar = .SHIFTIOP (5, src, dst, .SRLI))
    (known : decodeGPR t src = some value) :
    BodyReplay base stop t [observed t (sitePC base i) (siteAt i)]
      (registerStep base i t dst (value >>> 5)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst (value >>> 5)
  have input : decodeGPR prepared src = some value :=
    (decodeGPR_put_pc _ _ _).trans known
  have run : (executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_SHIFTIOP 5 src dst .SRLI).run prepared = _
    have read := read_gpr_known _ _ _ input
    simp only [execute_SHIFTIOP,run_bind,read,run_pure]
    rw [assignGPR_run]
    rfl
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

end Discv5.OnNodes.RISCV64
