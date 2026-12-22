import ImportedProofs.Secp256k1Sign.WhoEmptyBytesRISCV64
import ImportedProofs.Secp256k1Sign.WhoCodeRISCV64
import ImportedProofs.Discv5ReseedRISCV64.LocalStep

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (subExec WrapperFetchPermission)
open Crypto.ARM64.Imported (allPerm_true_iff)

theorem instruction {site : Site} (atSite : site ∈ sites .linuxNode) :
    let a := cpu.pc + BitVec.ofNat 64 site.offset
    a.toNat % 2 = 0 ∧ WrapperFetchPermission {cpu with pc := a} ∧
      instructionBits cpu.mem a = site.encoding.fetchResult := by
  have valid : ∀ site ∈ sites .linuxNode, site.offset % 2 = 0 ∧ site.offset + 4 ≤ 542 := by
    decide +kernel
  obtain ⟨even,bound⟩ := valid site atSite
  let a := cpu.pc + BitVec.ofNat 64 site.offset
  have exec : cpu.mem.canExec a 4 = true := by
    apply (allPerm_true_iff cpu.mem (·.x) a 4).mpr
    intro i hi
    unfold a
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact code _ (by omega)
  refine ⟨?_,⟨fun _ => exec,?_,?_⟩,?_⟩
  · rw [addr _ (by omega)]
    omega
  · intro _
    change cpu.mem.canExec a 2 = true
    simpa using subExec cpu.mem a exec 0 (by decide)
  · intro _ _
    exact subExec cpu.mem a exec 2 (by decide)
  · apply encoding (encoding_at atSite)
    intro k hk
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact byte _ (by omega)

end Discv5.OnWhoareyou.RISCV64.Example
