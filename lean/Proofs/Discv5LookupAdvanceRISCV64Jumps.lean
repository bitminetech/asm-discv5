import Proofs.Discv5LookupAdvanceRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.LookupAdvance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord word_regs)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_put_pc store_word_result assignGPR
  assignGPR_nextPC assignGPR_run)

open Discv5.NodeAdd.RISCV64 (Kept)
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem lookup_distances_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 53))
    (aligned : Sail.BitVec.access (childPC base .lookup_distances) 0 = 0#1) :
    BodyReplay base stop s [mark base 53]
      (called s (childPC base .lookup_distances) (sitePC base 54)) :=
  call (region _ (Kept.refl _) rfl) 53 54 pc .lookup_distances (-296) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem request_start_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 60))
    (aligned : Sail.BitVec.access (childPC base .request_start) 0 = 0#1) :
    BodyReplay base stop s [mark base 60]
      (called s (childPC base .request_start) (sitePC base 61)) :=
  call (region _ (Kept.refl _) rfl) 60 61 pc .request_start (-1212) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem emit_done_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 75))
    (aligned : Sail.BitVec.access (childPC base .emit_done) 0 = 0#1) :
    BodyReplay base stop s [mark base 75]
      (called s (childPC base .emit_done) (sitePC base 76)) :=
  call (region _ (Kept.refl _) rfl) 75 76 pc .emit_done (-1540) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

end Discv5.LookupAdvance.RISCV64
