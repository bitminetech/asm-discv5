import Proofs.Discv5PacketEncodeRISCV64CryptoArgs

import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Sail.ConcurrencyInterfaceV1
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord word_regs)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_put_pc store_word_result)

def storedWord (linked : LinkedImage) (p : Placement) (base : Address) (i : SiteIndex) (s : Machine) (address value : Address) : Machine :=
  put (patchWord (put s .nextPC (fallPC linked base i)) (p.physical address) value) .PC (fallPC linked base i)

theorem store_dword {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready linked p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC linked base i))
    (src dst : regidx) (imm : BitVec 12) (origin value : Address)
    (op : (siteAt linked i).scalar = .STORE (imm, src, dst, 8))
    (based : decodeGPR s dst = some origin) (loaded : decodeGPR s src = some value)
    (grant : OrdinaryWordWrite (put s .nextPC (fallPC linked base i)) (origin + imm.signExtend 64)
      (p.physical (origin + imm.signExtend 64)))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    let address := origin + imm.signExtend 64
    BodyReplay linked base stop s [(s,siteAt linked i)] (storedWord linked p base i s address value) := by
  let address := origin + imm.signExtend 64
  let ready := put s .nextPC (fallPC linked base i)
  let patched := patchWord ready (p.physical address) value
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt linked i).scalar).run ready =
      .ok (.Retire_Success ()) patched := by
    rw [op]
    change (execute_STORE imm src dst 8).run ready = _
    exact store_word_result src dst imm grant aligned ((decodeGPR_put_pc _ _ _).trans based)
      ((decodeGPR_put_pc _ _ _).trans loaded) rfl
  have next : patched.regs.get? .nextPC = some (fallPC linked base i) := by
    unfold patched
    rw [word_regs]
    exact read_put _ _ _
  exact retire_at entry i atPC effect next

end Discv5.PacketEncode.RISCV64
