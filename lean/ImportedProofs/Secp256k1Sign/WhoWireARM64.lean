import ImportedProofs.Secp256k1Sign.WhoDeliveryPairARM64
import ImportedProofs.Secp256k1Sign.WhoEncoderPairARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : State} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.ARM64.Binding}

open Discv5.PacketEncode.ARM64 (History Entry Execution checkTrace instructionBound Children CallWords Peer)

structure WirePlan where
  children : Children
  calls : CallWords
  actual : Nat
  bind : Fin 32 → SendMessage.ARM64.Binding

variable {P : WirePlan}

structure EncodedPacket (l : LinkLayout) (P : WirePlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State)
    (xs : History) (z : State) : Prop where
  start : AtEncoder l s i j.val pt keys sig t
  rights : Entry P.children P.calls (encoder i j.val) i.layout.frame
    (OnWhoareyou.packet i j.val pt keys sig) (SendMessage.encoderLoan i.layout code) t
  execute : ∃ peer tick, Execution P.children P.calls (encoder i j.val) i.layout.frame
    (OnWhoareyou.packet i j.val pt keys sig) (SendMessage.encoderLoan i.layout code) peer tick t xs z
  bound : xs.steps (checkTrace P.children (encoder i j.val) t (OnWhoareyou.packet i j.val pt keys sig)).length ≤
    instructionBound (OnWhoareyou.packet i j.val pt keys sig)
  send : AtSend s i j.val pt keys sig (afterEncoding l z)

structure WireAccess (l : LinkLayout) (P : WirePlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State) : Prop where
  ret : ScanReturn s i
  rights : Entry P.children P.calls (encoder i j.val) i.layout.frame
    (OnWhoareyou.packet i j.val pt keys sig) (SendMessage.encoderLoan i.layout code) t
  deliver : ∀ {xs z}, EncodedPacket l P s i j pt keys sig code t xs z →
    DeliveryAccess l P.actual P.bind s i j pt keys sig code (afterEncoding l z)

structure WireStates where
  history : History
  encoded : State
  output : PacketEncode.Output
  delivery : DeliveryStates
  events : DeliveryTrace

structure Transmitted (l : LinkLayout) (P : WirePlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State)
    (w : WireStates) : Prop where
  packet : EncodedPacket l P s i j pt keys sig code t w.history w.encoded
  delivered : DeliveryRun l P.actual P.bind s i j pt keys sig w.output code
    (afterEncoding l w.encoded) w.delivery w.events
  queue : w.events.queue.length ≤ SendPacket.ARM64.executionBound (invokeSite l .send (afterEncoding l w.encoded))
  nonce : w.events.nonce.length ≤ 64
  scan : w.events.scan.length ≤ 354

noncomputable def WireStates.observations (w : WireStates) (l : LinkLayout) (P : WirePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : State) :=
  (w.history.observe (checkTrace P.children (encoder i j.val) t (OnWhoareyou.packet i j.val pt keys sig)),
    decodedEvents (block l (.test .encoded)) w.encoded,
    w.delivery.observations l (afterEncoding l w.encoded),w.events)

end Discv5.OnWhoareyou.ARM64
