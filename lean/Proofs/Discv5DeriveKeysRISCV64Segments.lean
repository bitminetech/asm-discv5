import Proofs.Discv5DeriveKeysRISCV64WalkPublic

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission dataTrace
  step_keeps_permissions step_preserves_permission fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}

def testSites (layout : LinkLayout) := ((sites layout).drop 30).take 1
def jumpSites (layout : LinkLayout) := ((sites layout).drop 96).take 1
def invalidSites (layout : LinkLayout) := ((sites layout).drop 97).take 1

theorem entry_block (layout : LinkLayout) : Block layout 0 (entryPrefix layout) prefixOps :=
  ⟨fun _ h => List.mem_of_mem_take h, entry_ops layout, by cases layout <;> decide +kernel⟩

theorem Setup.segment (b : Setup) (layout : LinkLayout) :
    Block layout b.offset (b.block layout) b.code := by
  refine ⟨?_, b.checked layout, ?_⟩
  · cases b <;> exact fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)
  · cases b <;> cases layout <;> decide +kernel

theorem publish_block (layout : LinkLayout) : Block layout 264 (publishSites layout) publishCode :=
  ⟨fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h), publish_checked layout,
    by cases layout <;> decide +kernel⟩

theorem exit_block (layout : LinkLayout) : Block layout 302 (exitSuffix layout) exitOps :=
  ⟨fun _ h => List.mem_of_mem_drop h, exit_ops layout, by cases layout <;> decide +kernel⟩

theorem test_block (layout : LinkLayout) : Block layout 76 (testSites layout) [checkStatus] :=
  ⟨fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h), (status_ops layout).1,
    by cases layout <;> decide +kernel⟩

theorem jump_block (layout : LinkLayout) : Block layout 298 (jumpSites layout) [jumpSuccess] :=
  ⟨fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h),
    by cases layout <;> decide +kernel, by cases layout <;> decide +kernel⟩

theorem invalid_block (layout : LinkLayout) : Block layout 300 (invalidSites layout) [invalidStatus] :=
  ⟨fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h),
    by cases layout <;> decide +kernel, by cases layout <;> decide +kernel⟩

end Discv5.DeriveKeys.RISCV64
