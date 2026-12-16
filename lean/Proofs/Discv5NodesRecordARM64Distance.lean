import Proofs.Discv5NodesRecordARM64Port

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 47000
set_option maxHeartbeats 3800000

def distanceTrace (base : Address) := [mark base 61,mark base 62,mark base 63,mark base 64]

def sendDistance (l : Layout) (base : Address) (s : State) :=
  let a := update s 0 l.request.base (sitePC base 62)
  let b := update a 1 2264 (sitePC base 63)
  let c := update b 1 l.output.base (sitePC base 64)
  (c.writeReg64 .lr (sitePC base 65)).setPC (childPC base .distance)

theorem send_distance {initial s : State} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 61 s) (work : s.readReg64 (.gpr 28) = l.workspace.base)
    (request : s.readReg64 (.gpr 20) = l.request.base) :
    Replay initial.pc (continuation initial) s (distanceTrace initial.pc) (sendDistance l initial.pc s) := by
  let a := update s 0 l.request.base (sitePC initial.pc 62)
  let b := update a 1 2264 (sitePC initial.pc 63)
  obtain ⟨r61,c62⟩ := cursor.reg (j := 62) entry 0 l.request.base
    ((move_gpr initial.pc s .x0 (.gpr 20)).trans
      (congrArg (fun x => (s.writeReg64 .x0 x).advancePC) request)) rfl rfl
  obtain ⟨r62,c63⟩ := c62.reg (j := 63) entry 1 2264 rfl rfl rfl
  obtain ⟨r63,c64⟩ := c63.reg (j := 64) entry 1 l.output.base
    ((add_gpr initial.pc b .x1 (.gpr 28) .x1).trans
      (congrArg (fun x => (b.writeReg64 .x1 (x+2264#64)).advancePC) work)) rfl rfl
  have r64 := c64.call (j := 65) entry .distance (-15104) rfl rfl rfl
  exact r61.append (r62.append (r63.append r64))

end Discv5.NodesRecord.ARM64
