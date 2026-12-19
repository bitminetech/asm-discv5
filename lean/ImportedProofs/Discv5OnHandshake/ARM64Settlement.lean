import ImportedProofs.Discv5OnHandshake.ARM64Links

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


structure Protected (c : Driver l code d b initial) (i : Input)
    (es : List Event) (t : State) : Prop where
  children : Chain (Audit c i) ((plan l initial).parts i) initial es t
  mapped : LocalSafety l initial (es.flatMap Event.localOps)
  saved : (OnMessagePacket.saves l).Valid
  stack : ∀ q, (OnMessagePacket.saves l).Contains q → l.stack.Contains q

theorem protection {es} (env : Entry c i) (path : Execution c i es t) :
    Protected c i es t := by
  have audit := ((handshake_complete env.boundary).2 _ _ path).1
  have area := OnMessagePacket.saves_inside env.boundary.valid
  refine ⟨audit,?_,area.1,area.2⟩
  rw [local_trace audit]
  exact local_safety env

structure Settlement (c : Driver l code d b initial) (i : Input)
    (es : List Event) (t : State) : Prop where
  children : Chain (Audit c i) ((plan l initial).parts i) initial es t
  calls : ((plan l initial).parts i).filterMap Part.port = itinerary i
  once : (itinerary i).Nodup
  bounded : (itinerary i).length ≤ 11
  commits : (((plan l initial).parts i).filterMap Part.port).flatMap (Port.effectsAt i (reference i)) = effects i
  final : Result c i t
  acceptedBounds : ∀ j src k clear, reference i = .accepted j src k clear →
    j < 32 ∧ j ∉ (probe i).cleared ∧ 1 ≤ clear.size ∧ clear.size ≤ 1094

theorem settled {es} (env : Entry c i) (path : Execution c i es t) :
    Settlement c i es t := by
  obtain ⟨audit,result⟩ := (handshake_complete env.boundary).2 _ _ path
  refine ⟨audit,Plan.itinerary_eq _ _,(itinerary_bound i).1,(itinerary_bound i).2,
    Plan.effects_eq _ _,result,?_⟩
  intro j src k clear success
  obtain ⟨bound,live,lo,hi,_⟩ := committed (Classical.choice env.boundary.decoded) success
  exact ⟨bound,live,lo,hi⟩

end Discv5.OnHandshake.ARM64
