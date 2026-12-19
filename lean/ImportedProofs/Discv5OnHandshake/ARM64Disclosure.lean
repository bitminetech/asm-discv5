import ImportedProofs.Discv5OnHandshake.PublicDecision
import ImportedProofs.Discv5OnHandshake.ARM64Clock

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

structure Disclosure (c : Driver l code d b initial) (c' : Driver l code d' b' other)
    (i j : Input) (es fs : List Event) (t t' : State) : Prop where
  selection : (reference i).selection = (reference j).selection
  first : Settlement c i es t
  second : Settlement c' j fs t'
  calls : Chain (Coupled c c' i j) ((plan l initial).parts i) (initial,other) (es.zip fs) (t,t')

theorem disclose {es fs} (a : Entry c i) (b : Entry c' j) (same : Comparable c c' i j)
    (left : Execution c i es t) (right : Execution c' j fs t') :
    Disclosure c c' i j es fs t t' :=
  ⟨same.visible.selection (Classical.choice a.boundary.decoded) (Classical.choice b.boundary.decoded),
   settled a left,settled b right,(paired a.boundary b.boundary same left right).2.2⟩

end Discv5.OnHandshake.ARM64
