import Proofs.Discv5TimersRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.Timers.RISCV64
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

theorem request_end_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 29))
    (aligned : Sail.BitVec.access (childPC base .request_end) 0 = 0#1) :
    BodyReplay base stop s [mark base 29]
      (called s (childPC base .request_end) (sitePC base 30)) :=
  call (region _ (Kept.refl _) rfl) 29 30 pc .request_end (-6114) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem request_start_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 62))
    (aligned : Sail.BitVec.access (childPC base .request_start) 0 = 0#1) :
    BodyReplay base stop s [mark base 62]
      (called s (childPC base .request_start) (sitePC base 63)) :=
  call (region _ (Kept.refl _) rfl) 62 63 pc .request_start (-6466) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem lookup_start_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 79))
    (aligned : Sail.BitVec.access (childPC base .lookup_start) 0 = 0#1) :
    BodyReplay base stop s [mark base 79]
      (called s (childPC base .lookup_start) (sitePC base 80)) :=
  call (region _ (Kept.refl _) rfl) 79 80 pc .lookup_start (-5226) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem lookup_advance_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 86))
    (aligned : Sail.BitVec.access (childPC base .lookup_advance) 0 = 0#1) :
    BodyReplay base stop s [mark base 86]
      (called s (childPC base .lookup_advance) (sitePC base 87)) :=
  call (region _ (Kept.refl _) rfl) 86 87 pc .lookup_advance (-5504) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

end Discv5.Timers.RISCV64
