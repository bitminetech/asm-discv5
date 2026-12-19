import ImportedProofs.Discv5OnHandshake.PlanCost
import ImportedProofs.Discv5OnHandshake.RISCV64Decisions
import ImportedProofs.Discv5OnHandshake.RISCV64Leave

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

def plan (base : Word) (l : Layout) (initial : Machine) : Plan Access where
  enter := entryTrace base l initial
  call := callTrace base
  miss := missTrace base
  slot := keepSlotTrace base
  count := readCountTrace base l.scratch.base ++ absentRecordTrace base
  reserve := reserveTrace base ++ ([mark base 30] ++ sizeTrace base (arena l).base)
  decoded := decodeFailedTrace base
  compare := idMismatchTrace base
  supplied := fromRecordTrace base ++ [mark base 49]
  lookup := noPeerTrace base
  cached := fromCacheTrace base
  invalid := badIdentityTrace base
  verdict := resultAddrTrace base ++ (readVerdictTrace base (l.scratch.base + 11016) ++
    (expectedOneTrace base ++ badSignatureTrace base))
  derived := badKeyTrace base
  opened := badTagTrace base
  consume := fun j => consumeTrace base (challengeSlot l j).base
  route := cachedTrace base
  leave := exitTrace initial base

theorem local_bound (base : Word) (l : Layout) (initial : Machine) (i : Input) :
    Plan.cost ((plan base l initial).parts i) ≤ 132 := by
  apply Plan.bounded
  intro j
  exact Nat.le_refl 132

end Discv5.OnHandshake.RISCV64
