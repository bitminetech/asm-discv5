import Proofs.Discv5RequestsResendRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.RequestsResend.RISCV64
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

theorem node_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 28))
    (aligned : Sail.BitVec.access (childPC base .equalBytes) 0 = 0#1) :
    BodyReplay base stop s [mark base 28]
      (called s (childPC base .equalBytes) (sitePC base 29)) :=
  call (region _ (Kept.refl _) rfl) 28 29 pc .equalBytes (-14570) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem endpoint_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33))
    (aligned : Sail.BitVec.access (childPC base .equalBytes) 0 = 0#1) :
    BodyReplay base stop s [mark base 33]
      (called s (childPC base .equalBytes) (sitePC base 34)) :=
  call (region _ (Kept.refl _) rfl) 33 34 pc .equalBytes (-14588) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem message_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37))
    (aligned : Sail.BitVec.access (childPC base .message) 0 = 0#1) :
    BodyReplay base stop s [mark base 37]
      (called s (childPC base .message) (sitePC base 38)) :=
  call (region _ (Kept.refl _) rfl) 37 38 pc .message (-5222) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem send_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 41))
    (aligned : Sail.BitVec.access (childPC base .send) 0 = 0#1) :
    BodyReplay base stop s [mark base 41]
      (called s (childPC base .send) (sitePC base 42)) :=
  call (region _ (Kept.refl _) rfl) 41 42 pc .send (-6354) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem nonce_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 45))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s [mark base 45]
      (called s (childPC base .copy) (sitePC base 46)) :=
  call (region _ (Kept.refl _) rfl) 45 46 pc .copy (-14670) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

end Discv5.RequestsResend.RISCV64
