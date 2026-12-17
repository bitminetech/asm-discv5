import Proofs.Discv5RequestStartRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.RequestStart.RISCV64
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

theorem clear_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33))
    (aligned : Sail.BitVec.access (childPC base .zero) 0 = 0#1) :
    BodyReplay base stop s [mark base 33]
      (called s (childPC base .zero) (sitePC base 34)) :=
  call (region _ (Kept.refl _) rfl) 33 34 pc .zero (-9670) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem node_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s [mark base 37]
      (called s (childPC base .copy) (sitePC base 38)) :=
  call (region _ (Kept.refl _) rfl) 37 38 pc .copy (-9714) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem message_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 59))
    (aligned : Sail.BitVec.access (childPC base .message) 0 = 0#1) :
    BodyReplay base stop s [mark base 59]
      (called s (childPC base .message) (sitePC base 60)) :=
  call (region _ (Kept.refl _) rfl) 59 60 pc .message (-370) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem send_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 63))
    (aligned : Sail.BitVec.access (childPC base .send) 0 = 0#1) :
    BodyReplay base stop s [mark base 63]
      (called s (childPC base .send) (sitePC base 64)) :=
  call (region _ (Kept.refl _) rfl) 63 64 pc .send (-1502) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem nonce_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 67))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s [mark base 67]
      (called s (childPC base .copy) (sitePC base 68)) :=
  call (region _ (Kept.refl _) rfl) 67 68 pc .copy (-9818) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

end Discv5.RequestStart.RISCV64
