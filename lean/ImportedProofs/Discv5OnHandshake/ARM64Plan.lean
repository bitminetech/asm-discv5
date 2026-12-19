import ImportedProofs.Discv5OnHandshake.PlanCost
import ImportedProofs.Discv5OnHandshake.ARM64Decisions
import ImportedProofs.Discv5OnHandshake.ARM64Leave

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

def plan (l : Layout) (initial : State) : Plan Access where
  enter := entryTrace l initial
  call := callTrace initial.pc
  miss := missTrace initial.pc
  slot := keepSlotTrace initial.pc
  count := readCountTrace initial.pc (l.scratch.base + 352) ++ absentRecordTrace initial.pc
  reserve := reserveTrace initial.pc ++ sizeTrace initial.pc (arena l).base
  decoded := decodeFailedTrace initial.pc
  compare := idMismatchTrace initial.pc
  supplied := fromRecordTrace initial.pc ++ [mark initial.pc 37]
  lookup := noPeerTrace initial.pc
  cached := fromCacheTrace initial.pc
  invalid := badIdentityTrace initial.pc
  verdict := resultAddrTrace initial.pc ++ (readVerdictTrace initial.pc (l.scratch.base + 11016) ++
    badSignatureTrace initial.pc)
  derived := badKeyTrace initial.pc
  opened := badTagTrace initial.pc
  consume := fun j => consumeTrace initial.pc (marker l j).base
  route := cachedTrace initial.pc
  leave := finishTrace initial

theorem local_bound (l : Layout) (initial : State) (i : Input) :
    Plan.cost ((plan l initial).parts i) ≤ 101 := by
  apply Plan.bounded
  intro j
  exact Nat.le_refl 101

end Discv5.OnHandshake.ARM64
