import Proofs.Discv5OnNodesRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.OnNodes.RISCV64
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
  call (region _ (Kept.refl _) rfl) 19 20 pc .msg_field (-2410) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem item_uint_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 22))
    (aligned : Sail.BitVec.access (childPC base .item_uint) 0 = 0#1) :
    BodyReplay base stop s [mark base 22]
      (called s (childPC base .item_uint) (sitePC base 23)) :=
  call (region _ (Kept.refl _) rfl) 22 23 pc .item_uint (-2354) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem msg_field_jump_2 {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 27))
    (aligned : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1) :
    BodyReplay base stop s [mark base 27]
      (called s (childPC base .msg_field) (sitePC base 28)) :=
  call (region _ (Kept.refl _) rfl) 27 28 pc .msg_field (-2432) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem load_be_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 35))
    (aligned : Sail.BitVec.access (childPC base .load_be) 0 = 0#1) :
    BodyReplay base stop s [mark base 35]
      (called s (childPC base .load_be) (sitePC base 36)) :=
  call (region _ (Kept.refl _) rfl) 35 36 pc .load_be (-13418) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem request_match_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 40))
    (aligned : Sail.BitVec.access (childPC base .request_match) 0 = 0#1) :
    BodyReplay base stop s [mark base 40]
      (called s (childPC base .request_match) (sitePC base 41)) :=
  call (region _ (Kept.refl _) rfl) 40 41 pc .request_match (-6968) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem nodes_record_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 92))
    (aligned : Sail.BitVec.access (childPC base .nodes_record) 0 = 0#1) :
    BodyReplay base stop s [mark base 92]
      (called s (childPC base .nodes_record) (sitePC base 93)) :=
  call (region _ (Kept.refl _) rfl) 92 93 pc .nodes_record (-696) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem request_end_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 109))
    (aligned : Sail.BitVec.access (childPC base .request_end) 0 = 0#1) :
    BodyReplay base stop s [mark base 109]
      (called s (childPC base .request_end) (sitePC base 110)) :=
  call (region _ (Kept.refl _) rfl) 109 110 pc .request_end (-3932) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

end Discv5.OnNodes.RISCV64
