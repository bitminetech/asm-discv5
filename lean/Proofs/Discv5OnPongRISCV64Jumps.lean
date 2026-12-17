import Proofs.Discv5OnPongRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.OnPong.RISCV64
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

theorem msg_field_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 19))
    (aligned : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1) :
    BodyReplay base stop s [mark base 19]
      (called s (childPC base .msg_field) (sitePC base 20)) :=
  call (region _ (Kept.refl _) rfl) 19 20 pc .msg_field (-922) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem item_uint_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 22))
    (aligned : Sail.BitVec.access (childPC base .item_uint) 0 = 0#1) :
    BodyReplay base stop s [mark base 22]
      (called s (childPC base .item_uint) (sitePC base 23)) :=
  call (region _ (Kept.refl _) rfl) 22 23 pc .item_uint (-866) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem load_be_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 27))
    (aligned : Sail.BitVec.access (childPC base .load_be) 0 = 0#1) :
    BodyReplay base stop s [mark base 27]
      (called s (childPC base .load_be) (sitePC base 28)) :=
  call (region _ (Kept.refl _) rfl) 27 28 pc .load_be (-11906) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem request_match_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 32))
    (aligned : Sail.BitVec.access (childPC base .request_match) 0 = 0#1) :
    BodyReplay base stop s [mark base 32]
      (called s (childPC base .request_match) (sitePC base 33)) :=
  call (region _ (Kept.refl _) rfl) 32 33 pc .request_match (-5456) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem msg_field_jump_4 {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37))
    (aligned : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1) :
    BodyReplay base stop s [mark base 37]
      (called s (childPC base .msg_field) (sitePC base 38)) :=
  call (region _ (Kept.refl _) rfl) 37 38 pc .msg_field (-972) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem msg_field_jump_5 {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 50))
    (aligned : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1) :
    BodyReplay base stop s [mark base 50]
      (called s (childPC base .msg_field) (sitePC base 51)) :=
  call (region _ (Kept.refl _) rfl) 50 51 pc .msg_field (-1010) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem item_uint_jump_6 {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 53))
    (aligned : Sail.BitVec.access (childPC base .item_uint) 0 = 0#1) :
    BodyReplay base stop s [mark base 53]
      (called s (childPC base .item_uint) (sitePC base 54)) :=
  call (region _ (Kept.refl _) rfl) 53 54 pc .item_uint (-954) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem action_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 61))
    (aligned : Sail.BitVec.access (childPC base .action) 0 = 0#1) :
    BodyReplay base stop s [mark base 61]
      (called s (childPC base .action) (sitePC base 62)) :=
  call (region _ (Kept.refl _) rfl) 61 62 pc .action (-6592) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem copy_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 77))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s [mark base 77]
      (called s (childPC base .copy) (sitePC base 78)) :=
  call (region _ (Kept.refl _) rfl) 77 78 pc .copy (-12206) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem copy_jump_9 {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 81))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s [mark base 81]
      (called s (childPC base .copy) (sitePC base 82)) :=
  call (region _ (Kept.refl _) rfl) 81 82 pc .copy (-12222) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem request_end_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 85))
    (aligned : Sail.BitVec.access (childPC base .request_end) 0 = 0#1) :
    BodyReplay base stop s [mark base 85]
      (called s (childPC base .request_end) (sitePC base 86)) :=
  call (region _ (Kept.refl _) rfl) 85 86 pc .request_end (-2376) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem node_find_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 88))
    (aligned : Sail.BitVec.access (childPC base .node_find) 0 = 0#1) :
    BodyReplay base stop s [mark base 88]
      (called s (childPC base .node_find) (sitePC base 89)) :=
  call (region _ (Kept.refl _) rfl) 88 89 pc .node_find (-5360) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem request_start_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 98))
    (aligned : Sail.BitVec.access (childPC base .request_start) 0 = 0#1) :
    BodyReplay base stop s [mark base 98]
      (called s (childPC base .request_start) (sitePC base 99)) :=
  call (region _ (Kept.refl _) rfl) 98 99 pc .request_start (-2652) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

end Discv5.OnPong.RISCV64
