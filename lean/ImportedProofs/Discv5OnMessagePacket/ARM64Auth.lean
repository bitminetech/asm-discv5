import ImportedProofs.Discv5OnMessagePacket.ARM64Handler

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open RequestDispatch (Chain)
open Crypto.ARM64.Imported (InstructionObservation)
open PacketEncode.ARM64 (fixedRegs)


variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

theorem complete_auth (env : Boundary c i) {j : Nat}
    (hit : session i = some j) (ok : authenticated i j)
    (start : Progress c i ((route l initial).dispatch j) s)
    (pc : Cursor initial 23 s) (ptr : s.sp = resumeSP l)
    (ctx : Context l.scratch.base s) (stored : s.readReg64 (.gpr 21) = (l.slot j).base)
    (prior : Reply.Stable l initial.mem s.mem)
    (input : HandleMessage.Incoming l s.mem (plaintext i j) 24) :
    Done c i ((route l initial).dispatch j) s (Result c i) := by
  obtain ⟨read,write,sep⟩ := env.host.stamp s j start.visit hit pc
  obtain ⟨path,next,context,change,stack⟩ := refresh_packet env.valid hit env.clock
    (prior.before env.valid env.ingress.outbound) env.host.platform.entry
    pc ctx stored read write sep
  have seg := native_segment (c := c) (i := i) path
  have ready := Progress.advance (more := [.native ((route l initial).call .dispatch),
    .dispatch j,.native (route l initial).joinHandler,.native (route l initial).leave])
    start seg change.saved (stamp_fixed _ _)
  have data := arrival env.valid env.reply env.clock env.ingress.outbound prior hit ok input change
  exact seg.prepend (complete_handle env (dispatch_path (Classical.choice env.decoded) hit ok).1
    ⟨ready,next,stack.trans ptr,context⟩ data)

end Discv5.OnMessagePacket.ARM64
