import ImportedProofs.Secp256k1Sign.WhoDeliveryPairX86_64
import ImportedProofs.Secp256k1Sign.WhoEncoderPairX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : Cpu} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.X86_64.Binding}

open Discv5.PacketEncode.X86_64 (History Entry Execution checkTrace instructionBound Children CallWords Peer)

structure WirePlan where
  children : Children
  calls : CallWords
  copy : Copy.X86_64.Grants
  auth : Crypto.Baseline.Authority
  permissions : SendPacket.X86_64.Grants
  finish : MsgFinish.X86_64.Authority
  actual : Nat
  bind : Fin 32 → SendMessage.X86_64.Binding

variable {P : WirePlan}

structure EncodedPacket (l : LinkLayout) (P : WirePlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu)
    (xs : History) (z : Cpu) : Prop where
  start : AtEncoder l s i j.val pt keys sig t
  rights : Entry P.children P.calls P.copy P.auth (encoder i j.val) i.layout.frame
    (OnWhoareyou.packet i j.val pt keys sig) (SendMessage.encoderLoan i.layout code) t
  execute : ∃ peer tick, Execution P.children P.calls P.copy P.auth (encoder i j.val) i.layout.frame
    (OnWhoareyou.packet i j.val pt keys sig) (SendMessage.encoderLoan i.layout code) peer tick t xs z
  bound : xs.steps (checkTrace (encoder i j.val) t (OnWhoareyou.packet i j.val pt keys sig)).length ≤
    instructionBound (OnWhoareyou.packet i j.val pt keys sig)
  send : AtSend s i j.val pt keys sig (afterEncoding l z)

structure WireAccess (l : LinkLayout) (P : WirePlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu) : Prop where
  ret : ScanReturn s i
  exitPC : canonical (s.rip + 593) = true
  rights : Entry P.children P.calls P.copy P.auth (encoder i j.val) i.layout.frame
    (OnWhoareyou.packet i j.val pt keys sig) (SendMessage.encoderLoan i.layout code) t
  deliver : ∀ {xs z}, EncodedPacket l P s i j pt keys sig code t xs z →
    DeliveryAccess l P.actual P.permissions P.copy P.finish P.bind s i j pt keys sig code (afterEncoding l z)

structure WireStates where
  history : History
  encoded : Cpu
  output : PacketEncode.Output
  delivery : DeliveryStates
  events : DeliveryTrace

structure Transmitted (l : LinkLayout) (P : WirePlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu)
    (w : WireStates) : Prop where
  packet : EncodedPacket l P s i j pt keys sig code t w.history w.encoded
  delivered : DeliveryRun l P.actual P.permissions P.copy P.finish P.bind s i j pt keys sig w.output code
    (afterEncoding l w.encoded) w.delivery w.events
  queue : w.events.queue.length ≤ 2740
  nonce : w.events.nonce.length ≤ 16
  scan : w.events.scan.length ≤ 354

noncomputable def WireStates.observations (w : WireStates) (l : LinkLayout)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : Cpu) :=
  (w.history.observe i.layout.frame (checkTrace (encoder i j.val) t (OnWhoareyou.packet i j.val pt keys sig)),
    parentTrace (block l (.test .encoded)) w.encoded,
    w.delivery.observations l (afterEncoding l w.encoded),w.events)

end Discv5.OnWhoareyou.X86_64
