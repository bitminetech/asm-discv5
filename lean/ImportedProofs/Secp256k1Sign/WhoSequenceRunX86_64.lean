import ImportedProofs.Secp256k1Sign.WhoRecordRouteX86_64
import ImportedProofs.Secp256k1Sign.WhoSequenceTraceX86_64
import ImportedProofs.Secp256k1Sign.WhoMessageTransmitX86_64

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

open Discv5.PacketEncode.X86_64 (Peer)

variable {P : WirePlan}

structure SequenceAccess (l : LinkLayout) (P : WirePlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu) : Prop where
  compare : canonical (s.rip + 455) = true
  record : RecordAccess l P s i j pt keys sig code (checkRecord t)

structure SequenceStates where
  atMessage : Cpu
  events : List Copy.X86_64.Observation
  message : MessageStates

structure SequenceRun (l : LinkLayout) (P : WirePlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu)
    (w : SequenceStates) : Prop where
  start : AtSequence s i j.val pt keys sig t
  compare : canonical (s.rip + 455) = true
  record : RecordPath l P.copy s i j pt keys sig (checkRecord t)
    w.atMessage w.events
  message : Messaged l P s i j pt keys sig code w.atMessage w.message

noncomputable def SequenceStates.observations (w : SequenceStates) (l : LinkLayout)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : Cpu) :=
  (parentTrace (block l (.test .attach)) t,
    recordObservations l i (checkRecord t),w.events,
    w.message.observations l i j pt keys sig w.atMessage)

def SequenceStates.releases (X Y : SequenceStates) (l : LinkLayout) (i k : Input)
    (j : Fin 32) (keys keys' : SessionKeys) (code : Address → Prop) :=
  RequestsResend.Releases (forResend i).layout (scanLoan i.layout code)
    (RequestsResend.reference i.mem (forResend i).layout (forwarded i keys X.message.wire.output) (request i j.val))
    (RequestsResend.reference k.mem (forResend k).layout (forwarded k keys' Y.message.wire.output) (request k j.val))
    (byteView (invokeSite l .resend X.message.wire.delivery.copied).mem) (byteView (invokeSite l .resend Y.message.wire.delivery.copied).mem)
    (byteView X.message.wire.delivery.scanned.mem) (byteView Y.message.wire.delivery.scanned.mem)

theorem AtSequence.transmit (x : AtSequence s i j.val pt keys sig t)
    (y : AtSequence u k j.val qt keys' sig' v)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : SequenceAccess l P s i j pt keys sig code t)
    (right : SequenceAccess l P u k j qt keys' sig' code v)
    (pub : Public i k) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, SequenceRun l P s i j pt keys sig code t X ∧
      SequenceRun l P u k j qt keys' sig' code v Y ∧
      X.observations l i j pt keys sig t =
        Y.observations l k j qt keys' sig' v ∧
      X.releases Y l i k j keys keys' code := by
  have first := x.decide_record left.compare
  have second := y.decide_record right.compare
  have observed := AtSequence.events l x y pc pub.toSearchPublic
  obtain ⟨A,B,tr,lp,rp,events⟩ := first.attach second h g left.record right.record pub pc sp
  obtain ⟨X,Y,run,run',same,released⟩ := lp.ready.transmit rp.ready h g
    (left.record.send lp) (right.record.send rp) pub pc sp one two tick tick'
  refine ⟨⟨A,tr,X⟩,⟨B,tr,Y⟩,
    ⟨x,left.compare,lp,run⟩,⟨y,right.compare,rp,run'⟩,?_,released⟩
  simp only [SequenceStates.observations]
  exact Prod.ext observed (Prod.ext events (Prod.ext (Eq.refl tr) same))

end Discv5.OnWhoareyou.X86_64
