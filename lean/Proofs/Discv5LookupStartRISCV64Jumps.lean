import Proofs.Discv5LookupStartRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.LookupStart.RISCV64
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

theorem emit_done_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 29))
    (aligned : Sail.BitVec.access (childPC base .emit_done) 0 = 0#1) :
    BodyReplay base stop s [mark base 29]
      (called s (childPC base .emit_done) (sitePC base 30)) :=
  call (region _ (Kept.refl _) rfl) 29 30 pc .emit_done (-1658) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem zero_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33))
    (aligned : Sail.BitVec.access (childPC base .zero) 0 = 0#1) :
    BodyReplay base stop s [mark base 33]
      (called s (childPC base .zero) (sitePC base 34)) :=
  call (region _ (Kept.refl _) rfl) 33 34 pc .zero (-10966) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem copy_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s [mark base 37]
      (called s (childPC base .copy) (sitePC base 38)) :=
  call (region _ (Kept.refl _) rfl) 37 38 pc .copy (-11010) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem candidate_insert_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 51))
    (aligned : Sail.BitVec.access (childPC base .candidate_insert) 0 = 0#1) :
    BodyReplay base stop s [mark base 51]
      (called s (childPC base .candidate_insert) (sitePC base 52)) :=
  call (region _ (Kept.refl _) rfl) 51 52 pc .candidate_insert (-782) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem lookup_advance_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 57))
    (aligned : Sail.BitVec.access (childPC base .lookup_advance) 0 = 0#1) :
    BodyReplay base stop s [mark base 57]
      (called s (childPC base .lookup_advance) (sitePC base 58)) :=
  call (region _ (Kept.refl _) rfl) 57 58 pc .lookup_advance (-416) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

end Discv5.LookupStart.RISCV64
