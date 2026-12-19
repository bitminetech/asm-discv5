import ImportedProofs.Discv5OnHandshake.RISCV64Links

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}


structure Protected (c : Driver p linked l code d b initial) (i : Input)
    (es : List Event) (t : Machine) : Prop where
  children : Chain (Audit c i) ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i) initial es t
  mapped : LocalSafety p (MessageDecrypt.RISCV64.handshakeAddress linked) l initial (es.flatMap Event.localOps)
  saved : (OnMessagePacket.saves l).Valid
  stack : ∀ q, (OnMessagePacket.saves l).Contains q → l.stack.Contains q

theorem protection {es} (env : Entry c i) (path : Execution c i es t) :
    Protected c i es t := by
  have audit := ((handshake_complete env.boundary).2 _ _ path).1
  have area := OnMessagePacket.saves_inside env.boundary.valid
  refine ⟨audit,?_,area.1,area.2⟩
  rw [local_trace audit]
  exact local_safety env

structure Settlement (c : Driver p linked l code d b initial) (i : Input)
    (es : List Event) (t : Machine) : Prop where
  children : Chain (Audit c i) ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i) initial es t
  calls : ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i).filterMap Part.port = itinerary i
  once : (itinerary i).Nodup
  bounded : (itinerary i).length ≤ 11
  commits : (((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i).filterMap Part.port).flatMap (Port.effectsAt i (reference i)) = effects i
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

end Discv5.OnHandshake.RISCV64
