import ImportedProofs.Secp256k1Sign.WhoWirePairRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}

open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.Reseed.RISCV64 (PeerWrite)

variable {P : WirePlan}


structure MessagePath (r : Runtime layout ordinary) (P : WirePlan) (a : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine)
    (z y : RegisterMachine) (tr : List RequestMessage.RISCV64.Access) : Prop where
  issued : Invoked r 121 .message .message s m z
  start : MessageStart r P.place a i j.val pt keys sig (invoke r .message .message s) z
  executed : RequestMessage.RISCV64.Completed (target r.link r.initial.pc .message) z y tr
  result : AfterMessage r i j.val pt keys sig (projection layout y (invoke r .message .message s)) y

structure MessageAccess (r : Runtime layout ordinary) (P : WirePlan) (a : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine) : Prop where
  free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b)
  rights : ∀ z, Invoked r 121 .message .message s m z → MessageRights r P.place a i z
  encode : ∀ {z y tr}, MessagePath r P a i j pt keys sig code s m z y tr →
    ∀ q ∈ Segment.encode.operands (projection layout y (invoke r .message .message s)), q.permitted (projection layout y (invoke r .message .message s)).mem = true
  wire : ∀ {z y tr w}, MessagePath r P a i j pt keys sig code s m z y tr →
    AtEncoder r i j.val pt keys sig (projection layout y (invoke r .message .message s)) y w →
    WireAccess r P i j pt keys sig code (projection layout y (invoke r .message .message s)) y w

structure MessageStates where
  entered : RegisterMachine
  encoder : RegisterMachine
  returned : RegisterMachine
  events : List RequestMessage.RISCV64.Access
  wire : WireStates

structure Messaged (r : Runtime layout ordinary) (P : WirePlan) (a : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine)
    (w : MessageStates) : Prop where
  path : MessagePath r P a i j pt keys sig code s m w.entered w.returned w.events
  cost : w.events.length ≤ 9600
  finish : Transmitted r P i j pt keys sig code (projection layout w.returned (invoke r .message .message s)) w.returned w.encoder w.wire

noncomputable def MessageStates.observations (w : MessageStates) (r : Runtime layout ordinary) (P : WirePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) :=
  (invokeEvents r .message s,w.events,invokeEvents r .encode (projection layout w.returned (invoke r .message .message s)),
    w.wire.observations r P i j pt keys sig (projection layout w.returned (invoke r .message .message s)) w.encoder)

end Discv5.OnWhoareyou.RISCV64
