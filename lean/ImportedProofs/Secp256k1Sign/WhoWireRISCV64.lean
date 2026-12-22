import ImportedProofs.Secp256k1Sign.WhoDeliveryPairRISCV64
import ImportedProofs.Secp256k1Sign.WhoEncoderPairRISCV64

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

open Discv5.PacketEncode.RISCV64 (History Entry Execution checkTrace instructionBound LinkedImage translation)
open Discv5.Reseed.RISCV64 (PeerWrite)

structure WirePlan where
  place : Placement
  linked : LinkedImage
  encode : PartySpace
  send : PartySpace
  nonce : PartySpace
  actual : Nat
  bind : Fin 32 → SendMessage.RISCV64.Binding

variable {P : WirePlan}

structure EncodedPacket (r : Runtime layout ordinary) (P : WirePlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m n : RegisterMachine)
    (xs : History) (z w : RegisterMachine) : Prop where
  start : AtEncoder r i j.val pt keys sig s m n
  rights : EncoderRights r P.place P.encode P.linked code i j.val pt keys sig n
  execute : ∃ peer tick, Execution P.linked P.place (target r.link r.initial.pc .encode) (encoder i j.val) i.layout.frame
    (OnWhoareyou.packet i j.val pt keys sig) (SendMessage.encoderLoan i.layout code) peer tick n xs z
  bound : xs.steps (checkTrace P.linked P.place (target r.link r.initial.pc .encode) (encoder i j.val) n (OnWhoareyou.packet i j.val pt keys sig)).length ≤
    instructionBound (OnWhoareyou.packet i j.val pt keys sig)
  send : AtSend r i j.val pt keys sig (projection layout z (encoderEntry r.link r.initial s)) z w

structure WireAccess (r : Runtime layout ordinary) (P : WirePlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m n : RegisterMachine) : Prop where
  rights : EncoderRights r P.place P.encode P.linked code i j.val pt keys sig n
  deliver : ∀ {xs z w}, EncodedPacket r P i j pt keys sig code s m n xs z w →
    DeliveryAccess r P.place P.send P.nonce P.actual P.bind i j pt keys sig code (projection layout z (encoderEntry r.link r.initial s)) w

structure WireStates where
  history : History
  encoded : RegisterMachine
  tested : RegisterMachine
  output : PacketEncode.Output
  delivery : DeliveryStates
  events : DeliveryTrace

structure Transmitted (r : Runtime layout ordinary) (P : WirePlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m n : RegisterMachine)
    (w : WireStates) : Prop where
  packet : EncodedPacket r P i j pt keys sig code s m n w.history w.encoded w.tested
  delivered : DeliveryRun r P.place P.send P.nonce P.actual P.bind i j pt keys sig w.output code
    (projection layout w.encoded (encoderEntry r.link r.initial s)) w.tested w.delivery w.events
  queue : w.events.queue.length ≤ 18000
  nonce : w.events.nonce.length = 86
  scan : w.events.scan.length ≤ 354

noncomputable def WireStates.observations (w : WireStates) (r : Runtime layout ordinary) (P : WirePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (n : RegisterMachine) :=
  (w.history.observe (checkTrace P.linked P.place (target r.link r.initial.pc .encode) (encoder i j.val) n (OnWhoareyou.packet i j.val pt keys sig)),
    wrapperObservations (projection layout w.encoded (encoderEntry r.link r.initial s)) (block r.link (.test .encoded)),
    w.delivery.observations r (projection layout w.encoded (encoderEntry r.link r.initial s)),w.events)

end Discv5.OnWhoareyou.RISCV64
