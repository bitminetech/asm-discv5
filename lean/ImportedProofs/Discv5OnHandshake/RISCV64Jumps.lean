import ImportedProofs.Discv5OnHandshake.RISCV64Unique
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.OnHandshake.RISCV64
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

theorem challenge_find_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 20))
    (aligned : Sail.BitVec.access (childPC base .challenge_find) 0 = 0#1) :
    BodyReplay base stop s [mark base 20]
      (called s (childPC base .challenge_find) (sitePC base 21)) :=
  call (region _ (Kept.refl _) rfl) 20 21 pc .challenge_find (-8526) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem enr_decode_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 36))
    (aligned : Sail.BitVec.access (childPC base .enr_decode) 0 = 0#1) :
    BodyReplay base stop s [mark base 36]
      (called s (childPC base .enr_decode) (sitePC base 37)) :=
  call (region _ (Kept.refl _) rfl) 36 37 pc .enr_decode (-13970) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem equal_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 43))
    (aligned : Sail.BitVec.access (childPC base .equal) 0 = 0#1) :
    BodyReplay base stop s [mark base 43]
      (called s (childPC base .equal) (sitePC base 44)) :=
  call (region _ (Kept.refl _) rfl) 43 44 pc .equal (-14842) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem node_find_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 52))
    (aligned : Sail.BitVec.access (childPC base .node_find) 0 = 0#1) :
    BodyReplay base stop s [mark base 52]
      (called s (childPC base .node_find) (sitePC base 53)) :=
  call (region _ (Kept.refl _) rfl) 52 53 pc .node_find (-8036) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem id_verify_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 62))
    (aligned : Sail.BitVec.access (childPC base .id_verify) 0 = 0#1) :
    BodyReplay base stop s [mark base 62]
      (called s (childPC base .id_verify) (sitePC base 63)) :=
  call (region _ (Kept.refl _) rfl) 62 63 pc .id_verify (-10648) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem first_copy_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 75))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s [mark base 75]
      (called s (childPC base .copy) (sitePC base 76)) :=
  call (region _ (Kept.refl _) rfl) 75 76 pc .copy (-14994) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem second_copy_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 78))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s [mark base 78]
      (called s (childPC base .copy) (sitePC base 79)) :=
  call (region _ (Kept.refl _) rfl) 78 79 pc .copy (-15006) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem derive_keys_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 88))
    (aligned : Sail.BitVec.access (childPC base .derive_keys) 0 = 0#1) :
    BodyReplay base stop s [mark base 88]
      (called s (childPC base .derive_keys) (sitePC base 89)) :=
  call (region _ (Kept.refl _) rfl) 88 89 pc .derive_keys (-11216) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem message_decrypt_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 100))
    (aligned : Sail.BitVec.access (childPC base .message_decrypt) 0 = 0#1) :
    BodyReplay base stop s [mark base 100]
      (called s (childPC base .message_decrypt) (sitePC base 101)) :=
  call (region _ (Kept.refl _) rfl) 100 101 pc .message_decrypt (-12040) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem session_put_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 111))
    (aligned : Sail.BitVec.access (childPC base .session_put) 0 = 0#1) :
    BodyReplay base stop s [mark base 111]
      (called s (childPC base .session_put) (sitePC base 112)) :=
  call (region _ (Kept.refl _) rfl) 111 112 pc .session_put (-9034) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem node_add_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 119))
    (aligned : Sail.BitVec.access (childPC base .node_add) 0 = 0#1) :
    BodyReplay base stop s [mark base 119]
      (called s (childPC base .node_add) (sitePC base 120)) :=
  call (region _ (Kept.refl _) rfl) 119 120 pc .node_add (-7478) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem handle_message_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 121))
    (aligned : Sail.BitVec.access (childPC base .handle_message) 0 = 0#1) :
    BodyReplay base stop s [mark base 121]
      (called s (childPC base .handle_message) (sitePC base 122)) :=
  call (region _ (Kept.refl _) rfl) 121 122 pc .handle_message (-3884) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

end Discv5.OnHandshake.RISCV64
