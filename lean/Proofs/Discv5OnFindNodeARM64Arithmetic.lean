import Proofs.Discv5OnFindNodeARM64Transfer
namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem read_index (base : Address) (s : State) :
    (program base).evalInst instructions[20]! s =
      (s.writeReg64 (.gpr 20) (s.readReg64 (.gpr 20) >>> 5)).advancePC := by
  change (program base).evalInst (.bitfield .W64 .UBFM (.gpr 20) (.gpr 20) 5 63) s = _
  rfl

theorem child_pointer (base : Address) (s : State) :
    (program base).evalInst instructions[27]! s =
      (s.writeReg64 (.gpr 1) (s.readReg64 (.gpr 27) + (s.readReg64 (.gpr 20) <<< 5))).advancePC := by
  change (s.writeReg64 (.gpr 1) (evalAddSub .W64 .ADD (s.readReg64 (.gpr 27))
    (s.readReg64 (.gpr 20) <<< (5 : Nat)) none).1).advancePC = _
  rw [Discv5.Model.Closer.ARM64.add_exact]

end Discv5.OnFindNode.ARM64
