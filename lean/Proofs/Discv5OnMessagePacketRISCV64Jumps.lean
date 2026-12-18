import Proofs.Discv5OnMessagePacketRISCV64Unique
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.OnMessagePacket.RISCV64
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

theorem session_find_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 19))
    (aligned : Sail.BitVec.access (childPC base .session_find) 0 = 0#1) :
    BodyReplay base stop s [mark base 19]
      (called s (childPC base .session_find) (sitePC base 20)) :=
  call (region _ (Kept.refl _) rfl) 19 20 pc .session_find (-7946) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem message_decrypt_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 30))
    (aligned : Sail.BitVec.access (childPC base .message_decrypt) 0 = 0#1) :
    BodyReplay base stop s [mark base 30]
      (called s (childPC base .message_decrypt) (sitePC base 31)) :=
  call (region _ (Kept.refl _) rfl) 30 31 pc .message_decrypt (-10878) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem handle_message_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 36))
    (aligned : Sail.BitVec.access (childPC base .handle_message) 0 = 0#1) :
    BodyReplay base stop s [mark base 36]
      (called s (childPC base .handle_message) (sitePC base 37)) :=
  call (region _ (Kept.refl _) rfl) 36 37 pc .handle_message (-2672) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem probe_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 42))
    (aligned : Sail.BitVec.access (childPC base .challenge_find) 0 = 0#1) :
    BodyReplay base stop s [mark base 42]
      (called s (childPC base .challenge_find) (sitePC base 43)) :=
  call (region _ (Kept.refl _) rfl) 42 43 pc .challenge_find (-7662) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem allocate_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 49))
    (aligned : Sail.BitVec.access (childPC base .challenge_find) 0 = 0#1) :
    BodyReplay base stop s [mark base 49]
      (called s (childPC base .challenge_find) (sitePC base 50)) :=
  call (region _ (Kept.refl _) rfl) 49 50 pc .challenge_find (-7680) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem challenge_new_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 53))
    (aligned : Sail.BitVec.access (childPC base .challenge_new) 0 = 0#1) :
    BodyReplay base stop s [mark base 53]
      (called s (childPC base .challenge_new) (sitePC base 54)) :=
  call (region _ (Kept.refl _) rfl) 53 54 pc .challenge_new (-5354) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem send_whoareyou_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 56))
    (aligned : Sail.BitVec.access (childPC base .send_whoareyou) 0 = 0#1) :
    BodyReplay base stop s [mark base 56]
      (called s (childPC base .send_whoareyou) (sitePC base 57)) :=
  call (region _ (Kept.refl _) rfl) 56 57 pc .send_whoareyou (-5138) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

end Discv5.OnMessagePacket.RISCV64
