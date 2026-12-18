import ImportedProofs.Discv5OnMessagePacket.RISCV64Links

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open RequestDispatch (Chain)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)
open PacketEncode.RISCV64 (ramView)
open PacketEncode.RISCV64 (fixedRegs)


variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {k : Nat} {e f : Event}

structure Protected (c : Driver p linked l code d b initial) (i : Input)
    (es : List Event) (t : Machine) : Prop where
  children : Chain (Audit c i) ((route linked l initial).parts i) initial es t
  mapped : LocalSafety p (MessageDecrypt.RISCV64.callerAddress linked) l initial (es.flatMap Event.localOps)
  saved : (OnMessagePacket.saves l).Valid
  stack : ∀ q, (OnMessagePacket.saves l).Contains q → l.stack.Contains q

theorem protection {es} (env : Entry c i) (path : Execution c i es t) :
    Protected c i es t := by
  have audit := ((packet_complete env.boundary).2 _ _ path).1
  have area := saves_inside env.boundary.valid
  refine ⟨audit,?_,area.1,area.2⟩
  rw [local_trace audit]
  exact local_safety env

/-- All issuing, expiry and queue transitions in order, including when
    capacity suppresses a response. The handler keeps its own settlement. -/
structure Settlement (c : Driver p linked l code d b initial) (i : Input)
    (es : List Event) (t : Machine) : Prop where
  children : Chain (Audit c i) ((route linked l initial).parts i) initial es t
  calls : ((route linked l initial).parts i).filterMap Part.port = itinerary i
  once : (itinerary i).Nodup
  bounded : (itinerary i).length ≤ 6
  commits : ((route linked l initial).parts i).flatMap (Part.effectsAt i) = effects i (reference i)
  clear : (fresh i).slotData.map UInt8.toBitVec = (ChallengeNew.reference (mint i)).clear
  wire : (ChallengeNew.packet (mint i)).encode i.sender = .ok (fresh i).wireBytes
  final : Result c i t

theorem settled {es} (env : Entry c i) (path : Execution c i es t) :
    Settlement c i es t := by
  obtain ⟨audit,result⟩ := (packet_complete env.boundary).2 _ _ path
  exact ⟨audit,Route.itinerary_eq _ _,itinerary_once i,itinerary_bound i,
    Route.commits _ (Classical.choice env.boundary.decoded),fresh_clear i,fresh_wire i,result⟩

structure Disclosure (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other)
    (i j : Input) (es fs : List Event) (t t' : Machine) : Prop where
  selection : reference i = reference j
  first : Settlement c i es t
  second : Settlement c' j fs t'
  calls : Chain (Coupled c c' i j) ((route linked l initial).parts i) (initial,other) (es.zip fs) (t,t')

theorem disclose {es fs} (a : Entry c i) (b : Entry c' j) (same : Comparable c c' i j)
    (left : Execution c i es t) (right : Execution c' j fs t') :
    Disclosure c c' i j es fs t t' :=
  ⟨same.visible.decision (Classical.choice a.boundary.decoded) (Classical.choice b.boundary.decoded),
   settled a left,settled b right,(paired a.boundary b.boundary same left right).2.2⟩

end Discv5.OnMessagePacket.RISCV64
