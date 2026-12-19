import ImportedProofs.Discv5OnAddNode.ARM64DecoderTrace
import ImportedProofs.Discv5OnHandshake.ARM64Comparability

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

variable {other s' t' : State} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver l code d' b' other} {j : Input} {e f : Event}

open private Discv5.OnAddNode.ARM64.pair from ImportedProofs.Discv5OnAddNode.ARM64DecoderTrace

theorem decode_trace (same : Comparable c c' i j)
    (seen : Both c c' i j (.child .decode) s s')
    (first : Audit c i (.child .decode) s e t) (second : Audit c' j (.child .decode) s' f t') :
    e = f := by
  obtain ⟨regs,visible⟩ := same.decode _ _ seen
  cases first with
  | decode x _ _ _ _ start path _ =>
  cases second with
  | decode y _ _ _ _ start' path' _ =>
    rw [Discv5.OnAddNode.ARM64.pair x y (by rw [same.deployment.start,same.deployment.record])
      (by rw [start,start']; exact regs) (by rw [start,start']; exact visible) path path']

end Discv5.OnHandshake.ARM64
