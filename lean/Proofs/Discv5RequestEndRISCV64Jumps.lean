import Proofs.Discv5RequestEndRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.RequestEnd.RISCV64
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

theorem node_find_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 23))
    (aligned : Sail.BitVec.access (childPC base .node_find) 0 = 0#1) :
    BodyReplay base stop s [mark base 23]
      (called s (childPC base .node_find) (sitePC base 24)) :=
  call (region _ (Kept.refl _) rfl) 23 24 pc .node_find (-3028) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem node_remove_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 43))
    (aligned : Sail.BitVec.access (childPC base .node_remove) 0 = 0#1) :
    BodyReplay base stop s [mark base 43]
      (called s (childPC base .node_remove) (sitePC base 44)) :=
  call (region _ (Kept.refl _) rfl) 43 44 pc .node_remove (-1940) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem candidate_find_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 59))
    (aligned : Sail.BitVec.access (childPC base .candidate_find) 0 = 0#1) :
    BodyReplay base stop s [mark base 59]
      (called s (childPC base .candidate_find) (sitePC base 60)) :=
  call (region _ (Kept.refl _) rfl) 59 60 pc .candidate_find (70) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem lookup_advance_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 67))
    (aligned : Sail.BitVec.access (childPC base .lookup_advance) 0 = 0#1) :
    BodyReplay base stop s [mark base 67]
      (called s (childPC base .lookup_advance) (sitePC base 68)) :=
  call (region _ (Kept.refl _) rfl) 67 68 pc .lookup_advance (608) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

end Discv5.RequestEnd.RISCV64
