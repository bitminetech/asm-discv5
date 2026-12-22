import ImportedProofs.Secp256k1Sign.WhoRecordRouteARM64
import ImportedProofs.Secp256k1Sign.WhoSequenceTraceARM64
import ImportedProofs.Secp256k1Sign.WhoMessageTransmitARM64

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

open Discv5.PacketEncode.ARM64 (Peer)

variable {P : WirePlan}

structure SequenceAccess (l : LinkLayout) (P : WirePlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State) : Prop where
  compare : CompareAccess t
  record : RecordAccess l P s i j pt keys sig code (checkRecord t)

structure SequenceStates where
  atMessage : State
  events : List Copy.ARM64.Observation
  message : MessageStates

structure SequenceRun (l : LinkLayout) (P : WirePlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State)
    (w : SequenceStates) : Prop where
  start : AtSequence s i j.val pt keys sig t
  compare : CompareAccess t
  record : RecordPath l s i j pt keys sig (checkRecord t)
    w.atMessage w.events
  message : Messaged l P s i j pt keys sig code w.atMessage w.message

noncomputable def SequenceStates.observations (w : SequenceStates) (l : LinkLayout) (P : WirePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : State) :=
  (decodedEvents (block l (.test .attach)) t,
    recordObservations l i (checkRecord t),w.events,
    w.message.observations l P i j pt keys sig w.atMessage)

def SequenceStates.releases (X Y : SequenceStates) (l : LinkLayout) (i k : Input)
    (j : Fin 32) (keys keys' : SessionKeys) (code : Address → Prop) :=
  RequestsResend.Releases (forResend i).layout (scanLoan i.layout code)
    (RequestsResend.reference i.mem (forResend i).layout (forwarded i keys X.message.wire.output) (request i j.val))
    (RequestsResend.reference k.mem (forResend k).layout (forwarded k keys' Y.message.wire.output) (request k j.val))
    (invokeSite l .resend X.message.wire.delivery.copied).mem (invokeSite l .resend Y.message.wire.delivery.copied).mem
    X.message.wire.delivery.scanned.mem Y.message.wire.delivery.scanned.mem

theorem AtSequence.transmit (x : AtSequence s i j.val pt keys sig t)
    (y : AtSequence u k j.val qt keys' sig' v)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : SequenceAccess l P s i j pt keys sig code t)
    (right : SequenceAccess l P u k j qt keys' sig' code v)
    (pub : Public i k) (pc : s.pc = u.pc) (sp : s.sp = u.sp) (lr : s.readReg64 .lr = u.readReg64 .lr)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, SequenceRun l P s i j pt keys sig code t X ∧
      SequenceRun l P u k j qt keys' sig' code v Y ∧
      X.observations l P i j pt keys sig t =
        Y.observations l P k j qt keys' sig' v ∧
      X.releases Y l i k j keys keys' code := by
  have first := x.decide_record left.compare
  have second := y.decide_record right.compare
  have observed := AtSequence.events l x y pc sp pub.toSearchPublic
    (h.send pub).toEncoderPublic.age left.compare right.compare
  obtain ⟨A,B,tr,lp,rp,events⟩ := first.attach second h g left.record right.record pub pc sp
  obtain ⟨X,Y,run,run',same,released⟩ := lp.ready.transmit rp.ready h g
    (left.record.send lp) (right.record.send rp) pub pc sp lr one two tick tick'
  refine ⟨⟨A,tr,X⟩,⟨B,tr,Y⟩,
    ⟨x,left.compare,lp,run⟩,⟨y,right.compare,rp,run'⟩,?_,released⟩
  simp only [SequenceStates.observations]
  exact Prod.ext observed (Prod.ext events (Prod.ext (Eq.refl tr) same))

end Discv5.OnWhoareyou.ARM64
