import Proofs.Discv5OnFindNodeRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.OnFindNode.RISCV64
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
    (pc : s.regs.get? .PC = some (sitePC base 16))
    (aligned : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1) :
    BodyReplay base stop s [mark base 16]
      (called s (childPC base .msg_field) (sitePC base 17)) :=
  call (region _ (Kept.refl _) rfl) 16 17 pc .msg_field (-1552) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem item_uint_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 39))
    (aligned : Sail.BitVec.access (childPC base .item_uint) 0 = 0#1) :
    BodyReplay base stop s [mark base 39]
      (called s (childPC base .item_uint) (sitePC base 40)) :=
  call (region _ (Kept.refl _) rfl) 39 40 pc .item_uint (-1560) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem log_distance_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 98))
    (aligned : Sail.BitVec.access (childPC base .log_distance) 0 = 0#1) :
    BodyReplay base stop s [mark base 98]
      (called s (childPC base .log_distance) (sitePC base 99)) :=
  call (region _ (Kept.refl _) rfl) 98 99 pc .log_distance (-12836) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem nodes_pack_jump {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 115))
    (aligned : Sail.BitVec.access (childPC base .nodes_pack) 0 = 0#1) :
    BodyReplay base stop s [mark base 115]
      (called s (childPC base .nodes_pack) (sitePC base 116)) :=
  call (region _ (Kept.refl _) rfl) 115 116 pc .nodes_pack (-502) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

theorem nodes_pack_jump_4 {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 120))
    (aligned : Sail.BitVec.access (childPC base .nodes_pack) 0 = 0#1) :
    BodyReplay base stop s [mark base 120]
      (called s (childPC base .nodes_pack) (sitePC base 121)) :=
  call (region _ (Kept.refl _) rfl) 120 121 pc .nodes_pack (-514) rfl rfl rfl aligned
    (region _ (kept_put (Kept.refl _) .nextPC _ rfl) rfl).compressed

end Discv5.OnFindNode.RISCV64
