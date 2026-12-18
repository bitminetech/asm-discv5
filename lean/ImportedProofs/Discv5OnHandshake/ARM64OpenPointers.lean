import ImportedProofs.Discv5OnHandshake.ARM64Launch
import ImportedProofs.Discv5OnHandshake.OpenBuffers
import ImportedProofs.Discv5MessageDecrypt.ARM64.Layout

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)

theorem decrypt_args {s : State} {l : Layout} {q : Pointers}
    (work : q.work = l.scratch.base)
    (a : Arguments q s .openMessage) :
    s.readReg64 (.gpr 0) = (decodedHeader l).base ∧
    s.readReg64 (.gpr 1) = (keyArea l).base ∧
    s.readReg64 (.gpr 2) = (inbound l).base ∧
    s.readReg64 (.gpr 3) = l.plaintext.base := by
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true] at a
  rw [work] at a
  exact a

end Discv5.OnHandshake.ARM64
