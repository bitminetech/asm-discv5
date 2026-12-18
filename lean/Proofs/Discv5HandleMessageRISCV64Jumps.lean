import Proofs.Discv5HandleMessageRISCV64Unique
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.HandleMessage.RISCV64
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

theorem copy_body_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 36))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s [mark base 36]
      (called s (childPC base .copy) (sitePC base 37)) :=
  call (region _ (Kept.refl _) rfl) 36 37 pc .copy (-11368) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem msg_field_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 56))
    (aligned : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1) :
    BodyReplay base stop s [mark base 56]
      (called s (childPC base .msg_field) (sitePC base 57)) :=
  call (region _ (Kept.refl _) rfl) 56 57 pc .msg_field (-308) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem copy_id_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 74))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s [mark base 74]
      (called s (childPC base .copy) (sitePC base 75)) :=
  call (region _ (Kept.refl _) rfl) 74 75 pc .copy (-11484) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem on_ping_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 78))
    (aligned : Sail.BitVec.access (childPC base .on_ping) 0 = 0#1) :
    BodyReplay base stop s [mark base 78]
      (called s (childPC base .on_ping) (sitePC base 79)) :=
  call (region _ (Kept.refl _) rfl) 78 79 pc .on_ping (264) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem on_pong_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 82))
    (aligned : Sail.BitVec.access (childPC base .on_pong) 0 = 0#1) :
    BodyReplay base stop s [mark base 82]
      (called s (childPC base .on_pong) (sitePC base 83)) :=
  call (region _ (Kept.refl _) rfl) 82 83 pc .on_pong (492) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem on_findnode_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 86))
    (aligned : Sail.BitVec.access (childPC base .on_findnode) 0 = 0#1) :
    BodyReplay base stop s [mark base 86]
      (called s (childPC base .on_findnode) (sitePC base 87)) :=
  call (region _ (Kept.refl _) rfl) 86 87 pc .on_findnode (1120) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem on_nodes_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 90))
    (aligned : Sail.BitVec.access (childPC base .on_nodes) 0 = 0#1) :
    BodyReplay base stop s [mark base 90]
      (called s (childPC base .on_nodes) (sitePC base 91)) :=
  call (region _ (Kept.refl _) rfl) 90 91 pc .on_nodes (1956) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem on_talkreq_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 94))
    (aligned : Sail.BitVec.access (childPC base .on_talkreq) 0 = 0#1) :
    BodyReplay base stop s [mark base 94]
      (called s (childPC base .on_talkreq) (sitePC base 95)) :=
  call (region _ (Kept.refl _) rfl) 94 95 pc .on_talkreq (360) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

end Discv5.HandleMessage.RISCV64
