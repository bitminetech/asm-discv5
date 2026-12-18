import Proofs.Discv5OnMessagePacketRISCV64Jumps

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord word_regs)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_put_pc store_word_result assignGPR
  assignGPR_nextPC assignGPR_run)

def storedWord (p : Placement) (base : Address) (i : SiteIndex) (s : Machine) (address value : Address) : Machine :=
  put (patchWord (put s .nextPC (fallPC base i)) (p.physical address) value) .PC (fallPC base i)

theorem store_dword {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (origin value : Address)
    (op : (siteAt i).scalar = .STORE (imm, src, dst, 8))
    (based : decodeGPR s dst = some origin) (loaded : decodeGPR s src = some value)
    (grant : OrdinaryWordWrite (put s .nextPC (fallPC base i)) (origin + imm.signExtend 64)
      (p.physical (origin + imm.signExtend 64)))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    let address := origin + imm.signExtend 64
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)] (storedWord p base i s address value) := by
  let address := origin + imm.signExtend 64
  let ready := put s .nextPC (fallPC base i)
  let patched := patchWord ready (p.physical address) value
  have effect : (executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) patched := by
    rw [op]
    change (execute_STORE imm src dst 8).run ready = _
    exact store_word_result src dst imm grant aligned ((decodeGPR_put_pc _ _ _).trans based)
      ((decodeGPR_put_pc _ _ _).trans loaded) rfl
  have next : patched.regs.get? .nextPC = some (fallPC base i) := by
    unfold patched
    rw [word_regs]
    exact read_put _ _ _
  exact retire_at entry i atPC effect next


open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.Bucket.RISCV64 (add_immediate put_replace)
open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_nextPC assignGPR_run load_byte_result branchTaken)

end Discv5.OnMessagePacket.RISCV64
