import Proofs.Discv5PacketEncodeRISCV64Resume

import Proofs.Discv5NodeRemoveRISCV64Store

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Sail.ConcurrencyInterfaceV1
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM patchRAM_at patchRAM_outside)
open Discv5.Model.NodeRemove.RISCV64 (write_byte_from_register run_storeByte)
open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc)

def putByte (s : Machine) (next physical : Address) (v : BitVec 8) :=
  put (patchRAM (put s .nextPC next) physical v) .PC next

theorem store_byte (entry : Ready linked p s base stop) (i : SiteIndex)
    (atPC : s.regs.get? .PC = some (sitePC linked base i))
    (src dst : regidx) (imm : BitVec 12) (origin value : Address)
    (op : (siteAt linked i).scalar = .STORE (imm,src,dst,1))
    (based : decodeGPR s dst = some origin) (loaded : decodeGPR s src = some value)
    (grant : OrdinaryByteWrite (put s .nextPC (fallPC linked base i)) (origin + imm.signExtend 64)
      (p.physical (origin + imm.signExtend 64))) :
    let addr := origin + imm.signExtend 64
    BodyReplay linked base stop s [(s,siteAt linked i)]
      (putByte s (fallPC linked base i) (p.physical addr) (value.setWidth 8)) := by
  let ready := put s .nextPC (fallPC linked base i)
  let patched := patchRAM ready (p.physical (origin + imm.signExtend 64)) (value.setWidth 8)
  have srcAt := read_gpr_known ready src value ((decodeGPR_put_pc _ _ _).trans loaded)
  have dstAt := read_gpr_known ready dst origin ((decodeGPR_put_pc _ _ _).trans based)
  have write := write_byte_from_register grant dst origin (imm.signExtend 64) dstAt rfl (value.setWidth 8)
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt linked i).scalar).run ready =
      .ok (.Retire_Success ()) patched := by
    rw [op]
    exact run_storeByte src dst imm value srcAt write
  have next : patched.regs.get? .nextPC = some (fallPC linked base i) := read_put _ _ _
  exact retire_at entry i atPC effect next

theorem store_value (s : Machine) (next addr : Address) (b : BitVec 8) :
    let t := putByte s next addr b
    t.regs.get? .PC = some next ∧ t.mem[addr.toNat]? = some b ∧
    (∀ a : Address, a ≠ addr → t.mem[a.toNat]? = s.mem[a.toNat]?) := by
  exact ⟨read_put _ _ _,patchRAM_at _ _ _,fun a diff => patchRAM_outside (put s .nextPC next) addr b a.toNat
    (fun h => diff (BitVec.eq_of_toNat_eq h))⟩

end Discv5.PacketEncode.RISCV64
