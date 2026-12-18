import ImportedProofs.Discv5OnMessagePacket.ARM64Launch
import ImportedProofs.Discv5OnMessagePacket.Buffers
import ImportedProofs.Discv5MessageDecrypt.ARM64.Layout

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)

theorem decrypt_args {s : State} {l : Layout} {i : Input} {k : Nat}
    (hit : session i = some k)
    (a : Arguments l.scratch.base (located l i) s .decrypt) :
    s.readReg64 (.gpr 0) = (decodedHeader l).base ∧
    s.readReg64 (.gpr 1) = (keyArea l k).base ∧
    s.readReg64 (.gpr 2) = (inbound l).base ∧
    s.readReg64 (.gpr 3) = l.plaintext.base := by
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true] at a
  rw [(session_address hit l).1] at a
  exact a

end Discv5.OnMessagePacket.ARM64
