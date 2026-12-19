import ImportedProofs.Discv5OnHandshake.PlanCost
import ImportedProofs.Discv5OnHandshake.X86_64Decisions
import ImportedProofs.Discv5OnHandshake.X86_64Leave

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

def plan (l : Layout) (initial : Cpu) : Plan Access where
  enter := entryTrace l initial
  call := callTrace initial.rip l
  miss := missTrace initial.rip
  slot := keepSlotTrace initial.rip
  count := absentRecordTrace initial.rip (l.scratch.base + 352)
  reserve := reserveTrace initial.rip ++ [writeEvent initial.rip 21 (arena l).base]
  decoded := decodeFailedTrace initial.rip
  compare := idMismatchTrace initial.rip
  supplied := fromRecordTrace initial.rip ++ [event initial.rip 35]
  lookup := noPeerTrace initial.rip
  cached := fromCacheTrace initial.rip
  invalid := badIdentityTrace initial.rip
  verdict := badSignatureTrace initial.rip (l.scratch.base + 11016)
  derived := badKeyTrace initial.rip
  opened := badTagTrace initial.rip
  consume := fun j => [writeEvent initial.rip 81 (marker l j).base]
  route := cachedTrace initial.rip
  leave := finishTrace initial

theorem local_bound (l : Layout) (initial : Cpu) (i : Input) :
    Plan.cost ((plan l initial).parts i) ≤ 92 := by
  apply Plan.bounded
  intro j
  exact Nat.le_refl 92

end Discv5.OnHandshake.X86_64
